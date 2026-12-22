use pg_query::{NodeEnum, protobuf};

pub(crate) fn collect_range_vars(node: &protobuf::Node) -> Vec<(String, String)> {
    let mut visitor = RangeVarCollector {
        scope: Vec::new(),
        out: Vec::new(),
    };
    visitor.visit_node(node);
    visitor.out
}

pub(crate) fn collect_column_refs(node: &protobuf::Node, out: &mut Vec<String>) {
    let mut visitor = ColumnRefCollector { out };
    visitor.visit_node(node);
}

pub(crate) fn collect_func_calls(node: &protobuf::Node) -> Vec<(String, String, usize)> {
    let mut visitor = FuncCallCollector { out: Vec::new() };
    visitor.visit_node(node);
    visitor.out
}

pub(crate) fn collect_type_names(node: &protobuf::Node) -> Vec<(String, String)> {
    let mut visitor = TypeNameCollector { out: Vec::new() };
    visitor.visit_node(node);
    visitor.out
}

trait Visitor {
    fn on_range_var(&mut self, _r: &protobuf::RangeVar) {}
    fn on_column_ref(&mut self, _c: &protobuf::ColumnRef) {}
    fn on_func_call(&mut self, _f: &protobuf::FuncCall) {}
    fn on_type_name(&mut self, _t: &protobuf::TypeName) {}
    fn push_cte(&mut self, _name: &str) {}
    fn scope_len(&self) -> usize {
        0
    }
    fn truncate_scope(&mut self, _len: usize) {}

    fn visit_node(&mut self, node: &protobuf::Node) {
        if let Some(inner) = node.node.as_ref() {
            self.visit_node_enum(inner);
        }
    }

    fn visit_opt_box_node(&mut self, node: &Option<Box<protobuf::Node>>) {
        if let Some(n) = node.as_deref() {
            self.visit_node(n);
        }
    }

    fn visit_nodes(&mut self, nodes: &[protobuf::Node]) {
        for n in nodes {
            self.visit_node(n);
        }
    }

    fn visit_with_clause(&mut self, w: &protobuf::WithClause) {
        let protobuf::WithClause {
            ctes,
            recursive,
            location: _,
        } = w;
        for cte_node in ctes {
            if let Some(NodeEnum::CommonTableExpr(cte)) = cte_node.node.as_ref() {
                if *recursive {
                    self.push_cte(&cte.ctename);
                    self.visit_common_table_expr(cte);
                } else {
                    self.visit_common_table_expr(cte);
                    self.push_cte(&cte.ctename);
                }
            } else {
                self.visit_node(cte_node);
            }
        }
    }

    fn visit_range_var(&mut self, r: &protobuf::RangeVar) {
        self.on_range_var(r);
        let protobuf::RangeVar {
            catalogname: _,
            schemaname: _,
            relname: _,
            inh: _,
            relpersistence: _,
            alias,
            location: _,
        } = r;
        if let Some(v) = alias {
            self.visit_alias(v);
        }
    }

    fn visit_column_ref(&mut self, c: &protobuf::ColumnRef) {
        self.on_column_ref(c);
        let protobuf::ColumnRef {
            fields,
            location: _,
        } = c;
        self.visit_nodes(fields);
    }

    fn visit_select_stmt(&mut self, s: &protobuf::SelectStmt) {
        let protobuf::SelectStmt {
            distinct_clause,
            into_clause,
            target_list,
            from_clause,
            where_clause,
            group_clause,
            group_distinct: _,
            having_clause,
            window_clause,
            values_lists,
            sort_clause,
            limit_offset,
            limit_count,
            limit_option: _,
            locking_clause,
            with_clause,
            op: _,
            all: _,
            larg,
            rarg,
        } = s;
        let saved = self.scope_len();
        if let Some(w) = with_clause {
            self.visit_with_clause(w);
        }
        self.visit_nodes(distinct_clause);
        if let Some(v) = into_clause.as_deref() {
            self.visit_into_clause(v);
        }
        self.visit_nodes(target_list);
        self.visit_nodes(from_clause);
        self.visit_opt_box_node(where_clause);
        self.visit_nodes(group_clause);
        self.visit_opt_box_node(having_clause);
        self.visit_nodes(window_clause);
        self.visit_nodes(values_lists);
        self.visit_nodes(sort_clause);
        self.visit_opt_box_node(limit_offset);
        self.visit_opt_box_node(limit_count);
        self.visit_nodes(locking_clause);
        if let Some(v) = larg.as_deref() {
            self.visit_select_stmt(v);
        }
        if let Some(v) = rarg.as_deref() {
            self.visit_select_stmt(v);
        }
        self.truncate_scope(saved);
    }

    fn visit_insert_stmt(&mut self, s: &protobuf::InsertStmt) {
        let protobuf::InsertStmt {
            relation,
            cols,
            select_stmt,
            on_conflict_clause,
            returning_clause,
            with_clause,
            r#override: _,
        } = s;
        if let Some(r) = relation {
            self.visit_range_var(r);
        }
        let saved = self.scope_len();
        if let Some(w) = with_clause {
            self.visit_with_clause(w);
        }
        self.visit_nodes(cols);
        self.visit_opt_box_node(select_stmt);
        if let Some(v) = on_conflict_clause.as_deref() {
            self.visit_on_conflict_clause(v);
        }
        if let Some(v) = returning_clause {
            self.visit_returning_clause(v);
        }
        self.truncate_scope(saved);
    }

    fn visit_update_stmt(&mut self, s: &protobuf::UpdateStmt) {
        let protobuf::UpdateStmt {
            relation,
            target_list,
            where_clause,
            from_clause,
            returning_clause,
            with_clause,
        } = s;
        if let Some(r) = relation {
            self.visit_range_var(r);
        }
        let saved = self.scope_len();
        if let Some(w) = with_clause {
            self.visit_with_clause(w);
        }
        self.visit_nodes(target_list);
        self.visit_opt_box_node(where_clause);
        self.visit_nodes(from_clause);
        if let Some(v) = returning_clause {
            self.visit_returning_clause(v);
        }
        self.truncate_scope(saved);
    }

    fn visit_delete_stmt(&mut self, s: &protobuf::DeleteStmt) {
        let protobuf::DeleteStmt {
            relation,
            using_clause,
            where_clause,
            returning_clause,
            with_clause,
        } = s;
        if let Some(r) = relation {
            self.visit_range_var(r);
        }
        let saved = self.scope_len();
        if let Some(w) = with_clause {
            self.visit_with_clause(w);
        }
        self.visit_nodes(using_clause);
        self.visit_opt_box_node(where_clause);
        if let Some(v) = returning_clause {
            self.visit_returning_clause(v);
        }
        self.truncate_scope(saved);
    }

    fn visit_merge_stmt(&mut self, s: &protobuf::MergeStmt) {
        let protobuf::MergeStmt {
            relation,
            source_relation,
            join_condition,
            merge_when_clauses,
            returning_clause,
            with_clause,
        } = s;
        if let Some(r) = relation {
            self.visit_range_var(r);
        }
        let saved = self.scope_len();
        if let Some(w) = with_clause {
            self.visit_with_clause(w);
        }
        self.visit_opt_box_node(source_relation);
        self.visit_opt_box_node(join_condition);
        self.visit_nodes(merge_when_clauses);
        if let Some(v) = returning_clause {
            self.visit_returning_clause(v);
        }
        self.truncate_scope(saved);
    }

    fn visit_alias(&mut self, x: &protobuf::Alias) {
        let protobuf::Alias {
            aliasname: _,
            colnames,
        } = x;
        self.visit_nodes(colnames);
    }

    fn visit_table_func(&mut self, x: &protobuf::TableFunc) {
        let protobuf::TableFunc {
            functype: _,
            ns_uris,
            ns_names,
            docexpr,
            rowexpr,
            colnames,
            coltypes,
            coltypmods,
            colcollations,
            colexprs,
            coldefexprs,
            colvalexprs,
            passingvalexprs,
            notnulls: _,
            plan,
            ordinalitycol: _,
            location: _,
        } = x;
        self.visit_nodes(ns_uris);
        self.visit_nodes(ns_names);
        self.visit_opt_box_node(docexpr);
        self.visit_opt_box_node(rowexpr);
        self.visit_nodes(colnames);
        self.visit_nodes(coltypes);
        self.visit_nodes(coltypmods);
        self.visit_nodes(colcollations);
        self.visit_nodes(colexprs);
        self.visit_nodes(coldefexprs);
        self.visit_nodes(colvalexprs);
        self.visit_nodes(passingvalexprs);
        self.visit_opt_box_node(plan);
    }

    fn visit_from_expr(&mut self, x: &protobuf::FromExpr) {
        let protobuf::FromExpr { fromlist, quals } = x;
        self.visit_nodes(fromlist);
        self.visit_opt_box_node(quals);
    }

    fn visit_on_conflict_expr(&mut self, x: &protobuf::OnConflictExpr) {
        let protobuf::OnConflictExpr {
            action: _,
            arbiter_elems,
            arbiter_where,
            constraint: _,
            on_conflict_set,
            on_conflict_where,
            excl_rel_index: _,
            excl_rel_tlist,
        } = x;
        self.visit_nodes(arbiter_elems);
        self.visit_opt_box_node(arbiter_where);
        self.visit_nodes(on_conflict_set);
        self.visit_opt_box_node(on_conflict_where);
        self.visit_nodes(excl_rel_tlist);
    }

    fn visit_query(&mut self, x: &protobuf::Query) {
        let protobuf::Query {
            command_type: _,
            query_source: _,
            can_set_tag: _,
            utility_stmt,
            result_relation: _,
            has_aggs: _,
            has_window_funcs: _,
            has_target_srfs: _,
            has_sub_links: _,
            has_distinct_on: _,
            has_recursive: _,
            has_modifying_cte: _,
            has_for_update: _,
            has_row_security: _,
            has_group_rte: _,
            is_return: _,
            cte_list,
            rtable,
            rteperminfos,
            jointree,
            merge_action_list,
            merge_target_relation: _,
            merge_join_condition,
            target_list,
            r#override: _,
            on_conflict,
            returning_old_alias: _,
            returning_new_alias: _,
            returning_list,
            group_clause,
            group_distinct: _,
            grouping_sets,
            having_qual,
            window_clause,
            distinct_clause,
            sort_clause,
            limit_offset,
            limit_count,
            limit_option: _,
            row_marks,
            set_operations,
            constraint_deps,
            with_check_options,
            stmt_location: _,
            stmt_len: _,
        } = x;
        self.visit_opt_box_node(utility_stmt);
        self.visit_nodes(cte_list);
        self.visit_nodes(rtable);
        self.visit_nodes(rteperminfos);
        if let Some(v) = jointree.as_deref() {
            self.visit_from_expr(v);
        }
        self.visit_nodes(merge_action_list);
        self.visit_opt_box_node(merge_join_condition);
        self.visit_nodes(target_list);
        if let Some(v) = on_conflict.as_deref() {
            self.visit_on_conflict_expr(v);
        }
        self.visit_nodes(returning_list);
        self.visit_nodes(group_clause);
        self.visit_nodes(grouping_sets);
        self.visit_opt_box_node(having_qual);
        self.visit_nodes(window_clause);
        self.visit_nodes(distinct_clause);
        self.visit_nodes(sort_clause);
        self.visit_opt_box_node(limit_offset);
        self.visit_opt_box_node(limit_count);
        self.visit_nodes(row_marks);
        self.visit_opt_box_node(set_operations);
        self.visit_nodes(constraint_deps);
        self.visit_nodes(with_check_options);
    }

    fn visit_into_clause(&mut self, x: &protobuf::IntoClause) {
        let protobuf::IntoClause {
            rel,
            col_names,
            access_method: _,
            options,
            on_commit: _,
            table_space_name: _,
            view_query,
            skip_data: _,
        } = x;
        if let Some(v) = rel {
            self.visit_range_var(v);
        }
        self.visit_nodes(col_names);
        self.visit_nodes(options);
        if let Some(v) = view_query.as_deref() {
            self.visit_query(v);
        }
    }

    fn visit_var(&mut self, x: &protobuf::Var) {
        let protobuf::Var {
            xpr,
            varno: _,
            varattno: _,
            vartype: _,
            vartypmod: _,
            varcollid: _,
            varnullingrels: _,
            varlevelsup: _,
            varreturningtype: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_param(&mut self, x: &protobuf::Param) {
        let protobuf::Param {
            xpr,
            paramkind: _,
            paramid: _,
            paramtype: _,
            paramtypmod: _,
            paramcollid: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_aggref(&mut self, x: &protobuf::Aggref) {
        let protobuf::Aggref {
            xpr,
            aggfnoid: _,
            aggtype: _,
            aggcollid: _,
            inputcollid: _,
            aggargtypes,
            aggdirectargs,
            args,
            aggorder,
            aggdistinct,
            aggfilter,
            aggstar: _,
            aggvariadic: _,
            aggkind: _,
            agglevelsup: _,
            aggsplit: _,
            aggno: _,
            aggtransno: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(aggargtypes);
        self.visit_nodes(aggdirectargs);
        self.visit_nodes(args);
        self.visit_nodes(aggorder);
        self.visit_nodes(aggdistinct);
        self.visit_opt_box_node(aggfilter);
    }

    fn visit_grouping_func(&mut self, x: &protobuf::GroupingFunc) {
        let protobuf::GroupingFunc {
            xpr,
            args,
            refs,
            agglevelsup: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
        self.visit_nodes(refs);
    }

    fn visit_window_func(&mut self, x: &protobuf::WindowFunc) {
        let protobuf::WindowFunc {
            xpr,
            winfnoid: _,
            wintype: _,
            wincollid: _,
            inputcollid: _,
            args,
            aggfilter,
            run_condition,
            winref: _,
            winstar: _,
            winagg: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
        self.visit_opt_box_node(aggfilter);
        self.visit_nodes(run_condition);
    }

    fn visit_window_func_run_condition(&mut self, x: &protobuf::WindowFuncRunCondition) {
        let protobuf::WindowFuncRunCondition {
            xpr,
            opno: _,
            inputcollid: _,
            wfunc_left: _,
            arg,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_merge_support_func(&mut self, x: &protobuf::MergeSupportFunc) {
        let protobuf::MergeSupportFunc {
            xpr,
            msftype: _,
            msfcollid: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_subscripting_ref(&mut self, x: &protobuf::SubscriptingRef) {
        let protobuf::SubscriptingRef {
            xpr,
            refcontainertype: _,
            refelemtype: _,
            refrestype: _,
            reftypmod: _,
            refcollid: _,
            refupperindexpr,
            reflowerindexpr,
            refexpr,
            refassgnexpr,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(refupperindexpr);
        self.visit_nodes(reflowerindexpr);
        self.visit_opt_box_node(refexpr);
        self.visit_opt_box_node(refassgnexpr);
    }

    fn visit_func_expr(&mut self, x: &protobuf::FuncExpr) {
        let protobuf::FuncExpr {
            xpr,
            funcid: _,
            funcresulttype: _,
            funcretset: _,
            funcvariadic: _,
            funcformat: _,
            funccollid: _,
            inputcollid: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_named_arg_expr(&mut self, x: &protobuf::NamedArgExpr) {
        let protobuf::NamedArgExpr {
            xpr,
            arg,
            name: _,
            argnumber: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_op_expr(&mut self, x: &protobuf::OpExpr) {
        let protobuf::OpExpr {
            xpr,
            opno: _,
            opresulttype: _,
            opretset: _,
            opcollid: _,
            inputcollid: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_distinct_expr(&mut self, x: &protobuf::DistinctExpr) {
        let protobuf::DistinctExpr {
            xpr,
            opno: _,
            opresulttype: _,
            opretset: _,
            opcollid: _,
            inputcollid: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_null_if_expr(&mut self, x: &protobuf::NullIfExpr) {
        let protobuf::NullIfExpr {
            xpr,
            opno: _,
            opresulttype: _,
            opretset: _,
            opcollid: _,
            inputcollid: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_scalar_array_op_expr(&mut self, x: &protobuf::ScalarArrayOpExpr) {
        let protobuf::ScalarArrayOpExpr {
            xpr,
            opno: _,
            use_or: _,
            inputcollid: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_bool_expr(&mut self, x: &protobuf::BoolExpr) {
        let protobuf::BoolExpr {
            xpr,
            boolop: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_sub_link(&mut self, x: &protobuf::SubLink) {
        let protobuf::SubLink {
            xpr,
            sub_link_type: _,
            sub_link_id: _,
            testexpr,
            oper_name,
            subselect,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(testexpr);
        self.visit_nodes(oper_name);
        self.visit_opt_box_node(subselect);
    }

    fn visit_sub_plan(&mut self, x: &protobuf::SubPlan) {
        let protobuf::SubPlan {
            xpr,
            sub_link_type: _,
            testexpr,
            param_ids,
            plan_id: _,
            plan_name: _,
            first_col_type: _,
            first_col_typmod: _,
            first_col_collation: _,
            use_hash_table: _,
            unknown_eq_false: _,
            parallel_safe: _,
            set_param,
            par_param,
            args,
            startup_cost: _,
            per_call_cost: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(testexpr);
        self.visit_nodes(param_ids);
        self.visit_nodes(set_param);
        self.visit_nodes(par_param);
        self.visit_nodes(args);
    }

    fn visit_alternative_sub_plan(&mut self, x: &protobuf::AlternativeSubPlan) {
        let protobuf::AlternativeSubPlan { xpr, subplans } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(subplans);
    }

    fn visit_field_select(&mut self, x: &protobuf::FieldSelect) {
        let protobuf::FieldSelect {
            xpr,
            arg,
            fieldnum: _,
            resulttype: _,
            resulttypmod: _,
            resultcollid: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_field_store(&mut self, x: &protobuf::FieldStore) {
        let protobuf::FieldStore {
            xpr,
            arg,
            newvals,
            fieldnums,
            resulttype: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
        self.visit_nodes(newvals);
        self.visit_nodes(fieldnums);
    }

    fn visit_relabel_type(&mut self, x: &protobuf::RelabelType) {
        let protobuf::RelabelType {
            xpr,
            arg,
            resulttype: _,
            resulttypmod: _,
            resultcollid: _,
            relabelformat: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_coerce_via_io(&mut self, x: &protobuf::CoerceViaIo) {
        let protobuf::CoerceViaIo {
            xpr,
            arg,
            resulttype: _,
            resultcollid: _,
            coerceformat: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_array_coerce_expr(&mut self, x: &protobuf::ArrayCoerceExpr) {
        let protobuf::ArrayCoerceExpr {
            xpr,
            arg,
            elemexpr,
            resulttype: _,
            resulttypmod: _,
            resultcollid: _,
            coerceformat: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
        self.visit_opt_box_node(elemexpr);
    }

    fn visit_convert_rowtype_expr(&mut self, x: &protobuf::ConvertRowtypeExpr) {
        let protobuf::ConvertRowtypeExpr {
            xpr,
            arg,
            resulttype: _,
            convertformat: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_collate_expr(&mut self, x: &protobuf::CollateExpr) {
        let protobuf::CollateExpr {
            xpr,
            arg,
            coll_oid: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_case_expr(&mut self, x: &protobuf::CaseExpr) {
        let protobuf::CaseExpr {
            xpr,
            casetype: _,
            casecollid: _,
            arg,
            args,
            defresult,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
        self.visit_nodes(args);
        self.visit_opt_box_node(defresult);
    }

    fn visit_case_when(&mut self, x: &protobuf::CaseWhen) {
        let protobuf::CaseWhen {
            xpr,
            expr,
            result,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(expr);
        self.visit_opt_box_node(result);
    }

    fn visit_case_test_expr(&mut self, x: &protobuf::CaseTestExpr) {
        let protobuf::CaseTestExpr {
            xpr,
            type_id: _,
            type_mod: _,
            collation: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_array_expr(&mut self, x: &protobuf::ArrayExpr) {
        let protobuf::ArrayExpr {
            xpr,
            array_typeid: _,
            array_collid: _,
            element_typeid: _,
            elements,
            multidims: _,
            list_start: _,
            list_end: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(elements);
    }

    fn visit_row_expr(&mut self, x: &protobuf::RowExpr) {
        let protobuf::RowExpr {
            xpr,
            args,
            row_typeid: _,
            row_format: _,
            colnames,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
        self.visit_nodes(colnames);
    }

    fn visit_row_compare_expr(&mut self, x: &protobuf::RowCompareExpr) {
        let protobuf::RowCompareExpr {
            xpr,
            cmptype: _,
            opnos,
            opfamilies,
            inputcollids,
            largs,
            rargs,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(opnos);
        self.visit_nodes(opfamilies);
        self.visit_nodes(inputcollids);
        self.visit_nodes(largs);
        self.visit_nodes(rargs);
    }

    fn visit_coalesce_expr(&mut self, x: &protobuf::CoalesceExpr) {
        let protobuf::CoalesceExpr {
            xpr,
            coalescetype: _,
            coalescecollid: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_min_max_expr(&mut self, x: &protobuf::MinMaxExpr) {
        let protobuf::MinMaxExpr {
            xpr,
            minmaxtype: _,
            minmaxcollid: _,
            inputcollid: _,
            op: _,
            args,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
    }

    fn visit_sql_value_function(&mut self, x: &protobuf::SqlValueFunction) {
        let protobuf::SqlValueFunction {
            xpr,
            op: _,
            r#type: _,
            typmod: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_xml_expr(&mut self, x: &protobuf::XmlExpr) {
        let protobuf::XmlExpr {
            xpr,
            op: _,
            name: _,
            named_args,
            arg_names,
            args,
            xmloption: _,
            indent: _,
            r#type: _,
            typmod: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(named_args);
        self.visit_nodes(arg_names);
        self.visit_nodes(args);
    }

    fn visit_json_format(&mut self, x: &protobuf::JsonFormat) {
        let protobuf::JsonFormat {
            format_type: _,
            encoding: _,
            location: _,
        } = x;
    }

    fn visit_json_returning(&mut self, x: &protobuf::JsonReturning) {
        let protobuf::JsonReturning {
            format,
            typid: _,
            typmod: _,
        } = x;
        if let Some(v) = format {
            self.visit_json_format(v);
        }
    }

    fn visit_json_value_expr(&mut self, x: &protobuf::JsonValueExpr) {
        let protobuf::JsonValueExpr {
            raw_expr,
            formatted_expr,
            format,
        } = x;
        self.visit_opt_box_node(raw_expr);
        self.visit_opt_box_node(formatted_expr);
        if let Some(v) = format {
            self.visit_json_format(v);
        }
    }

    fn visit_json_constructor_expr(&mut self, x: &protobuf::JsonConstructorExpr) {
        let protobuf::JsonConstructorExpr {
            xpr,
            r#type: _,
            args,
            func,
            coercion,
            returning,
            absent_on_null: _,
            unique: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_nodes(args);
        self.visit_opt_box_node(func);
        self.visit_opt_box_node(coercion);
        if let Some(v) = returning {
            self.visit_json_returning(v);
        }
    }

    fn visit_json_is_predicate(&mut self, x: &protobuf::JsonIsPredicate) {
        let protobuf::JsonIsPredicate {
            expr,
            format,
            item_type: _,
            unique_keys: _,
            location: _,
        } = x;
        self.visit_opt_box_node(expr);
        if let Some(v) = format {
            self.visit_json_format(v);
        }
    }

    fn visit_json_behavior(&mut self, x: &protobuf::JsonBehavior) {
        let protobuf::JsonBehavior {
            btype: _,
            expr,
            coerce: _,
            location: _,
        } = x;
        self.visit_opt_box_node(expr);
    }

    fn visit_json_expr(&mut self, x: &protobuf::JsonExpr) {
        let protobuf::JsonExpr {
            xpr,
            op: _,
            column_name: _,
            formatted_expr,
            format,
            path_spec,
            returning,
            passing_names,
            passing_values,
            on_empty,
            on_error,
            use_io_coercion: _,
            use_json_coercion: _,
            wrapper: _,
            omit_quotes: _,
            collation: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(formatted_expr);
        if let Some(v) = format {
            self.visit_json_format(v);
        }
        self.visit_opt_box_node(path_spec);
        if let Some(v) = returning {
            self.visit_json_returning(v);
        }
        self.visit_nodes(passing_names);
        self.visit_nodes(passing_values);
        if let Some(v) = on_empty.as_deref() {
            self.visit_json_behavior(v);
        }
        if let Some(v) = on_error.as_deref() {
            self.visit_json_behavior(v);
        }
    }

    fn visit_json_table_path(&mut self, x: &protobuf::JsonTablePath) {
        let protobuf::JsonTablePath { name: _ } = x;
    }

    fn visit_json_table_path_scan(&mut self, x: &protobuf::JsonTablePathScan) {
        let protobuf::JsonTablePathScan {
            plan,
            path,
            error_on_error: _,
            child,
            col_min: _,
            col_max: _,
        } = x;
        self.visit_opt_box_node(plan);
        if let Some(v) = path {
            self.visit_json_table_path(v);
        }
        self.visit_opt_box_node(child);
    }

    fn visit_json_table_sibling_join(&mut self, x: &protobuf::JsonTableSiblingJoin) {
        let protobuf::JsonTableSiblingJoin { plan, lplan, rplan } = x;
        self.visit_opt_box_node(plan);
        self.visit_opt_box_node(lplan);
        self.visit_opt_box_node(rplan);
    }

    fn visit_null_test(&mut self, x: &protobuf::NullTest) {
        let protobuf::NullTest {
            xpr,
            arg,
            nulltesttype: _,
            argisrow: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_boolean_test(&mut self, x: &protobuf::BooleanTest) {
        let protobuf::BooleanTest {
            xpr,
            arg,
            booltesttype: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_merge_action(&mut self, x: &protobuf::MergeAction) {
        let protobuf::MergeAction {
            match_kind: _,
            command_type: _,
            r#override: _,
            qual,
            target_list,
            update_colnos,
        } = x;
        self.visit_opt_box_node(qual);
        self.visit_nodes(target_list);
        self.visit_nodes(update_colnos);
    }

    fn visit_coerce_to_domain(&mut self, x: &protobuf::CoerceToDomain) {
        let protobuf::CoerceToDomain {
            xpr,
            arg,
            resulttype: _,
            resulttypmod: _,
            resultcollid: _,
            coercionformat: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(arg);
    }

    fn visit_coerce_to_domain_value(&mut self, x: &protobuf::CoerceToDomainValue) {
        let protobuf::CoerceToDomainValue {
            xpr,
            type_id: _,
            type_mod: _,
            collation: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_set_to_default(&mut self, x: &protobuf::SetToDefault) {
        let protobuf::SetToDefault {
            xpr,
            type_id: _,
            type_mod: _,
            collation: _,
            location: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_current_of_expr(&mut self, x: &protobuf::CurrentOfExpr) {
        let protobuf::CurrentOfExpr {
            xpr,
            cvarno: _,
            cursor_name: _,
            cursor_param: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_next_value_expr(&mut self, x: &protobuf::NextValueExpr) {
        let protobuf::NextValueExpr {
            xpr,
            seqid: _,
            type_id: _,
        } = x;
        self.visit_opt_box_node(xpr);
    }

    fn visit_inference_elem(&mut self, x: &protobuf::InferenceElem) {
        let protobuf::InferenceElem {
            xpr,
            expr,
            infercollid: _,
            inferopclass: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(expr);
    }

    fn visit_returning_expr(&mut self, x: &protobuf::ReturningExpr) {
        let protobuf::ReturningExpr {
            xpr,
            retlevelsup: _,
            retold: _,
            retexpr,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(retexpr);
    }

    fn visit_target_entry(&mut self, x: &protobuf::TargetEntry) {
        let protobuf::TargetEntry {
            xpr,
            expr,
            resno: _,
            resname: _,
            ressortgroupref: _,
            resorigtbl: _,
            resorigcol: _,
            resjunk: _,
        } = x;
        self.visit_opt_box_node(xpr);
        self.visit_opt_box_node(expr);
    }

    fn visit_range_tbl_ref(&mut self, x: &protobuf::RangeTblRef) {
        let protobuf::RangeTblRef { rtindex: _ } = x;
    }

    fn visit_join_expr(&mut self, x: &protobuf::JoinExpr) {
        let protobuf::JoinExpr {
            jointype: _,
            is_natural: _,
            larg,
            rarg,
            using_clause,
            join_using_alias,
            quals,
            alias,
            rtindex: _,
        } = x;
        self.visit_opt_box_node(larg);
        self.visit_opt_box_node(rarg);
        self.visit_nodes(using_clause);
        if let Some(v) = join_using_alias {
            self.visit_alias(v);
        }
        self.visit_opt_box_node(quals);
        if let Some(v) = alias {
            self.visit_alias(v);
        }
    }

    fn visit_type_name(&mut self, x: &protobuf::TypeName) {
        self.on_type_name(x);
        let protobuf::TypeName {
            names,
            type_oid: _,
            setof: _,
            pct_type: _,
            typmods,
            typemod: _,
            array_bounds,
            location: _,
        } = x;
        self.visit_nodes(names);
        self.visit_nodes(typmods);
        self.visit_nodes(array_bounds);
    }

    fn visit_param_ref(&mut self, x: &protobuf::ParamRef) {
        let protobuf::ParamRef {
            number: _,
            location: _,
        } = x;
    }

    fn visit_a_expr(&mut self, x: &protobuf::AExpr) {
        let protobuf::AExpr {
            kind: _,
            name,
            lexpr,
            rexpr,
            rexpr_list_start: _,
            rexpr_list_end: _,
            location: _,
        } = x;
        self.visit_nodes(name);
        self.visit_opt_box_node(lexpr);
        self.visit_opt_box_node(rexpr);
    }

    fn visit_type_cast(&mut self, x: &protobuf::TypeCast) {
        let protobuf::TypeCast {
            arg,
            type_name,
            location: _,
        } = x;
        self.visit_opt_box_node(arg);
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
    }

    fn visit_collate_clause(&mut self, x: &protobuf::CollateClause) {
        let protobuf::CollateClause {
            arg,
            collname,
            location: _,
        } = x;
        self.visit_opt_box_node(arg);
        self.visit_nodes(collname);
    }

    fn visit_role_spec(&mut self, x: &protobuf::RoleSpec) {
        let protobuf::RoleSpec {
            roletype: _,
            rolename: _,
            location: _,
        } = x;
    }

    fn visit_window_def(&mut self, x: &protobuf::WindowDef) {
        let protobuf::WindowDef {
            name: _,
            refname: _,
            partition_clause,
            order_clause,
            frame_options: _,
            start_offset,
            end_offset,
            location: _,
        } = x;
        self.visit_nodes(partition_clause);
        self.visit_nodes(order_clause);
        self.visit_opt_box_node(start_offset);
        self.visit_opt_box_node(end_offset);
    }

    fn visit_func_call(&mut self, x: &protobuf::FuncCall) {
        self.on_func_call(x);
        let protobuf::FuncCall {
            funcname,
            args,
            agg_order,
            agg_filter,
            over,
            agg_within_group: _,
            agg_star: _,
            agg_distinct: _,
            func_variadic: _,
            funcformat: _,
            location: _,
        } = x;
        self.visit_nodes(funcname);
        self.visit_nodes(args);
        self.visit_nodes(agg_order);
        self.visit_opt_box_node(agg_filter);
        if let Some(v) = over.as_deref() {
            self.visit_window_def(v);
        }
    }

    fn visit_a_star(&mut self, x: &protobuf::AStar) {
        let protobuf::AStar {} = x;
    }

    fn visit_a_indices(&mut self, x: &protobuf::AIndices) {
        let protobuf::AIndices {
            is_slice: _,
            lidx,
            uidx,
        } = x;
        self.visit_opt_box_node(lidx);
        self.visit_opt_box_node(uidx);
    }

    fn visit_a_indirection(&mut self, x: &protobuf::AIndirection) {
        let protobuf::AIndirection { arg, indirection } = x;
        self.visit_opt_box_node(arg);
        self.visit_nodes(indirection);
    }

    fn visit_a_array_expr(&mut self, x: &protobuf::AArrayExpr) {
        let protobuf::AArrayExpr {
            elements,
            list_start: _,
            list_end: _,
            location: _,
        } = x;
        self.visit_nodes(elements);
    }

    fn visit_res_target(&mut self, x: &protobuf::ResTarget) {
        let protobuf::ResTarget {
            name: _,
            indirection,
            val,
            location: _,
        } = x;
        self.visit_nodes(indirection);
        self.visit_opt_box_node(val);
    }

    fn visit_multi_assign_ref(&mut self, x: &protobuf::MultiAssignRef) {
        let protobuf::MultiAssignRef {
            source,
            colno: _,
            ncolumns: _,
        } = x;
        self.visit_opt_box_node(source);
    }

    fn visit_sort_by(&mut self, x: &protobuf::SortBy) {
        let protobuf::SortBy {
            node,
            sortby_dir: _,
            sortby_nulls: _,
            use_op,
            location: _,
        } = x;
        self.visit_opt_box_node(node);
        self.visit_nodes(use_op);
    }

    fn visit_range_subselect(&mut self, x: &protobuf::RangeSubselect) {
        let protobuf::RangeSubselect {
            lateral: _,
            subquery,
            alias,
        } = x;
        self.visit_opt_box_node(subquery);
        if let Some(v) = alias {
            self.visit_alias(v);
        }
    }

    fn visit_range_function(&mut self, x: &protobuf::RangeFunction) {
        let protobuf::RangeFunction {
            lateral: _,
            ordinality: _,
            is_rowsfrom: _,
            functions,
            alias,
            coldeflist,
        } = x;
        self.visit_nodes(functions);
        if let Some(v) = alias {
            self.visit_alias(v);
        }
        self.visit_nodes(coldeflist);
    }

    fn visit_range_table_func(&mut self, x: &protobuf::RangeTableFunc) {
        let protobuf::RangeTableFunc {
            lateral: _,
            docexpr,
            rowexpr,
            namespaces,
            columns,
            alias,
            location: _,
        } = x;
        self.visit_opt_box_node(docexpr);
        self.visit_opt_box_node(rowexpr);
        self.visit_nodes(namespaces);
        self.visit_nodes(columns);
        if let Some(v) = alias {
            self.visit_alias(v);
        }
    }

    fn visit_range_table_func_col(&mut self, x: &protobuf::RangeTableFuncCol) {
        let protobuf::RangeTableFuncCol {
            colname: _,
            type_name,
            for_ordinality: _,
            is_not_null: _,
            colexpr,
            coldefexpr,
            location: _,
        } = x;
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
        self.visit_opt_box_node(colexpr);
        self.visit_opt_box_node(coldefexpr);
    }

    fn visit_range_table_sample(&mut self, x: &protobuf::RangeTableSample) {
        let protobuf::RangeTableSample {
            relation,
            method,
            args,
            repeatable,
            location: _,
        } = x;
        self.visit_opt_box_node(relation);
        self.visit_nodes(method);
        self.visit_nodes(args);
        self.visit_opt_box_node(repeatable);
    }

    fn visit_column_def(&mut self, x: &protobuf::ColumnDef) {
        let protobuf::ColumnDef {
            colname: _,
            type_name,
            compression: _,
            inhcount: _,
            is_local: _,
            is_not_null: _,
            is_from_type: _,
            storage: _,
            storage_name: _,
            raw_default,
            cooked_default,
            identity: _,
            identity_sequence,
            generated: _,
            coll_clause,
            coll_oid: _,
            constraints,
            fdwoptions,
            location: _,
        } = x;
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
        self.visit_opt_box_node(raw_default);
        self.visit_opt_box_node(cooked_default);
        if let Some(v) = identity_sequence {
            self.visit_range_var(v);
        }
        if let Some(v) = coll_clause.as_deref() {
            self.visit_collate_clause(v);
        }
        self.visit_nodes(constraints);
        self.visit_nodes(fdwoptions);
    }

    fn visit_table_like_clause(&mut self, x: &protobuf::TableLikeClause) {
        let protobuf::TableLikeClause {
            relation,
            options: _,
            relation_oid: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
    }

    fn visit_index_elem(&mut self, x: &protobuf::IndexElem) {
        let protobuf::IndexElem {
            name: _,
            expr,
            indexcolname: _,
            collation,
            opclass,
            opclassopts,
            ordering: _,
            nulls_ordering: _,
        } = x;
        self.visit_opt_box_node(expr);
        self.visit_nodes(collation);
        self.visit_nodes(opclass);
        self.visit_nodes(opclassopts);
    }

    fn visit_def_elem(&mut self, x: &protobuf::DefElem) {
        let protobuf::DefElem {
            defnamespace: _,
            defname: _,
            arg,
            defaction: _,
            location: _,
            arg_location: _,
        } = x;
        self.visit_opt_box_node(arg);
    }

    fn visit_locking_clause(&mut self, x: &protobuf::LockingClause) {
        let protobuf::LockingClause {
            locked_rels,
            strength: _,
            wait_policy: _,
        } = x;
        self.visit_nodes(locked_rels);
    }

    fn visit_xml_serialize(&mut self, x: &protobuf::XmlSerialize) {
        let protobuf::XmlSerialize {
            xmloption: _,
            expr,
            type_name,
            indent: _,
            location: _,
        } = x;
        self.visit_opt_box_node(expr);
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
    }

    fn visit_partition_elem(&mut self, x: &protobuf::PartitionElem) {
        let protobuf::PartitionElem {
            name: _,
            expr,
            collation,
            opclass,
            location: _,
        } = x;
        self.visit_opt_box_node(expr);
        self.visit_nodes(collation);
        self.visit_nodes(opclass);
    }

    fn visit_partition_spec(&mut self, x: &protobuf::PartitionSpec) {
        let protobuf::PartitionSpec {
            strategy: _,
            part_params,
            location: _,
        } = x;
        self.visit_nodes(part_params);
    }

    fn visit_partition_bound_spec(&mut self, x: &protobuf::PartitionBoundSpec) {
        let protobuf::PartitionBoundSpec {
            strategy: _,
            is_default: _,
            modulus: _,
            remainder: _,
            listdatums,
            lowerdatums,
            upperdatums,
            location: _,
        } = x;
        self.visit_nodes(listdatums);
        self.visit_nodes(lowerdatums);
        self.visit_nodes(upperdatums);
    }

    fn visit_partition_range_datum(&mut self, x: &protobuf::PartitionRangeDatum) {
        let protobuf::PartitionRangeDatum {
            kind: _,
            value,
            location: _,
        } = x;
        self.visit_opt_box_node(value);
    }

    fn visit_partition_cmd(&mut self, x: &protobuf::PartitionCmd) {
        let protobuf::PartitionCmd {
            name,
            bound,
            concurrent: _,
        } = x;
        if let Some(v) = name {
            self.visit_range_var(v);
        }
        if let Some(v) = bound {
            self.visit_partition_bound_spec(v);
        }
    }

    fn visit_table_sample_clause(&mut self, x: &protobuf::TableSampleClause) {
        let protobuf::TableSampleClause {
            tsmhandler: _,
            args,
            repeatable,
        } = x;
        self.visit_nodes(args);
        self.visit_opt_box_node(repeatable);
    }

    fn visit_range_tbl_entry(&mut self, x: &protobuf::RangeTblEntry) {
        let protobuf::RangeTblEntry {
            alias,
            eref,
            rtekind: _,
            relid: _,
            inh: _,
            relkind: _,
            rellockmode: _,
            perminfoindex: _,
            tablesample,
            subquery,
            security_barrier: _,
            jointype: _,
            joinmergedcols: _,
            joinaliasvars,
            joinleftcols,
            joinrightcols,
            join_using_alias,
            functions,
            funcordinality: _,
            tablefunc,
            values_lists,
            ctename: _,
            ctelevelsup: _,
            self_reference: _,
            coltypes,
            coltypmods,
            colcollations,
            enrname: _,
            enrtuples: _,
            groupexprs,
            lateral: _,
            in_from_cl: _,
            security_quals,
        } = x;
        if let Some(v) = alias {
            self.visit_alias(v);
        }
        if let Some(v) = eref {
            self.visit_alias(v);
        }
        if let Some(v) = tablesample.as_deref() {
            self.visit_table_sample_clause(v);
        }
        if let Some(v) = subquery.as_deref() {
            self.visit_query(v);
        }
        self.visit_nodes(joinaliasvars);
        self.visit_nodes(joinleftcols);
        self.visit_nodes(joinrightcols);
        if let Some(v) = join_using_alias {
            self.visit_alias(v);
        }
        self.visit_nodes(functions);
        if let Some(v) = tablefunc.as_deref() {
            self.visit_table_func(v);
        }
        self.visit_nodes(values_lists);
        self.visit_nodes(coltypes);
        self.visit_nodes(coltypmods);
        self.visit_nodes(colcollations);
        self.visit_nodes(groupexprs);
        self.visit_nodes(security_quals);
    }

    fn visit_rte_permission_info(&mut self, x: &protobuf::RtePermissionInfo) {
        let protobuf::RtePermissionInfo {
            relid: _,
            inh: _,
            required_perms: _,
            check_as_user: _,
            selected_cols: _,
            inserted_cols: _,
            updated_cols: _,
        } = x;
    }

    fn visit_range_tbl_function(&mut self, x: &protobuf::RangeTblFunction) {
        let protobuf::RangeTblFunction {
            funcexpr,
            funccolcount: _,
            funccolnames,
            funccoltypes,
            funccoltypmods,
            funccolcollations,
            funcparams: _,
        } = x;
        self.visit_opt_box_node(funcexpr);
        self.visit_nodes(funccolnames);
        self.visit_nodes(funccoltypes);
        self.visit_nodes(funccoltypmods);
        self.visit_nodes(funccolcollations);
    }

    fn visit_with_check_option(&mut self, x: &protobuf::WithCheckOption) {
        let protobuf::WithCheckOption {
            kind: _,
            relname: _,
            polname: _,
            qual,
            cascaded: _,
        } = x;
        self.visit_opt_box_node(qual);
    }

    fn visit_sort_group_clause(&mut self, x: &protobuf::SortGroupClause) {
        let protobuf::SortGroupClause {
            tle_sort_group_ref: _,
            eqop: _,
            sortop: _,
            reverse_sort: _,
            nulls_first: _,
            hashable: _,
        } = x;
    }

    fn visit_grouping_set(&mut self, x: &protobuf::GroupingSet) {
        let protobuf::GroupingSet {
            kind: _,
            content,
            location: _,
        } = x;
        self.visit_nodes(content);
    }

    fn visit_window_clause(&mut self, x: &protobuf::WindowClause) {
        let protobuf::WindowClause {
            name: _,
            refname: _,
            partition_clause,
            order_clause,
            frame_options: _,
            start_offset,
            end_offset,
            start_in_range_func: _,
            end_in_range_func: _,
            in_range_coll: _,
            in_range_asc: _,
            in_range_nulls_first: _,
            winref: _,
            copied_order: _,
        } = x;
        self.visit_nodes(partition_clause);
        self.visit_nodes(order_clause);
        self.visit_opt_box_node(start_offset);
        self.visit_opt_box_node(end_offset);
    }

    fn visit_row_mark_clause(&mut self, x: &protobuf::RowMarkClause) {
        let protobuf::RowMarkClause {
            rti: _,
            strength: _,
            wait_policy: _,
            pushed_down: _,
        } = x;
    }

    fn visit_infer_clause(&mut self, x: &protobuf::InferClause) {
        let protobuf::InferClause {
            index_elems,
            where_clause,
            conname: _,
            location: _,
        } = x;
        self.visit_nodes(index_elems);
        self.visit_opt_box_node(where_clause);
    }

    fn visit_on_conflict_clause(&mut self, x: &protobuf::OnConflictClause) {
        let protobuf::OnConflictClause {
            action: _,
            infer,
            target_list,
            where_clause,
            location: _,
        } = x;
        if let Some(v) = infer.as_deref() {
            self.visit_infer_clause(v);
        }
        self.visit_nodes(target_list);
        self.visit_opt_box_node(where_clause);
    }

    fn visit_cte_search_clause(&mut self, x: &protobuf::CteSearchClause) {
        let protobuf::CteSearchClause {
            search_col_list,
            search_breadth_first: _,
            search_seq_column: _,
            location: _,
        } = x;
        self.visit_nodes(search_col_list);
    }

    fn visit_cte_cycle_clause(&mut self, x: &protobuf::CteCycleClause) {
        let protobuf::CteCycleClause {
            cycle_col_list,
            cycle_mark_column: _,
            cycle_mark_value,
            cycle_mark_default,
            cycle_path_column: _,
            location: _,
            cycle_mark_type: _,
            cycle_mark_typmod: _,
            cycle_mark_collation: _,
            cycle_mark_neop: _,
        } = x;
        self.visit_nodes(cycle_col_list);
        self.visit_opt_box_node(cycle_mark_value);
        self.visit_opt_box_node(cycle_mark_default);
    }

    fn visit_common_table_expr(&mut self, x: &protobuf::CommonTableExpr) {
        let protobuf::CommonTableExpr {
            ctename: _,
            aliascolnames,
            ctematerialized: _,
            ctequery,
            search_clause,
            cycle_clause,
            location: _,
            cterecursive: _,
            cterefcount: _,
            ctecolnames,
            ctecoltypes,
            ctecoltypmods,
            ctecolcollations,
        } = x;
        self.visit_nodes(aliascolnames);
        self.visit_opt_box_node(ctequery);
        if let Some(v) = search_clause {
            self.visit_cte_search_clause(v);
        }
        if let Some(v) = cycle_clause.as_deref() {
            self.visit_cte_cycle_clause(v);
        }
        self.visit_nodes(ctecolnames);
        self.visit_nodes(ctecoltypes);
        self.visit_nodes(ctecoltypmods);
        self.visit_nodes(ctecolcollations);
    }

    fn visit_merge_when_clause(&mut self, x: &protobuf::MergeWhenClause) {
        let protobuf::MergeWhenClause {
            match_kind: _,
            command_type: _,
            r#override: _,
            condition,
            target_list,
            values,
        } = x;
        self.visit_opt_box_node(condition);
        self.visit_nodes(target_list);
        self.visit_nodes(values);
    }

    fn visit_returning_option(&mut self, x: &protobuf::ReturningOption) {
        let protobuf::ReturningOption {
            option: _,
            value: _,
            location: _,
        } = x;
    }

    fn visit_returning_clause(&mut self, x: &protobuf::ReturningClause) {
        let protobuf::ReturningClause { options, exprs } = x;
        self.visit_nodes(options);
        self.visit_nodes(exprs);
    }

    fn visit_trigger_transition(&mut self, x: &protobuf::TriggerTransition) {
        let protobuf::TriggerTransition {
            name: _,
            is_new: _,
            is_table: _,
        } = x;
    }

    fn visit_json_output(&mut self, x: &protobuf::JsonOutput) {
        let protobuf::JsonOutput {
            type_name,
            returning,
        } = x;
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
        if let Some(v) = returning {
            self.visit_json_returning(v);
        }
    }

    fn visit_json_argument(&mut self, x: &protobuf::JsonArgument) {
        let protobuf::JsonArgument { val, name: _ } = x;
        if let Some(v) = val.as_deref() {
            self.visit_json_value_expr(v);
        }
    }

    fn visit_json_func_expr(&mut self, x: &protobuf::JsonFuncExpr) {
        let protobuf::JsonFuncExpr {
            op: _,
            column_name: _,
            context_item,
            pathspec,
            passing,
            output,
            on_empty,
            on_error,
            wrapper: _,
            quotes: _,
            location: _,
        } = x;
        if let Some(v) = context_item.as_deref() {
            self.visit_json_value_expr(v);
        }
        self.visit_opt_box_node(pathspec);
        self.visit_nodes(passing);
        if let Some(v) = output {
            self.visit_json_output(v);
        }
        if let Some(v) = on_empty.as_deref() {
            self.visit_json_behavior(v);
        }
        if let Some(v) = on_error.as_deref() {
            self.visit_json_behavior(v);
        }
    }

    fn visit_json_table_path_spec(&mut self, x: &protobuf::JsonTablePathSpec) {
        let protobuf::JsonTablePathSpec {
            string,
            name: _,
            name_location: _,
            location: _,
        } = x;
        self.visit_opt_box_node(string);
    }

    fn visit_json_table(&mut self, x: &protobuf::JsonTable) {
        let protobuf::JsonTable {
            context_item,
            pathspec,
            passing,
            columns,
            on_error,
            alias,
            lateral: _,
            location: _,
        } = x;
        if let Some(v) = context_item.as_deref() {
            self.visit_json_value_expr(v);
        }
        if let Some(v) = pathspec.as_deref() {
            self.visit_json_table_path_spec(v);
        }
        self.visit_nodes(passing);
        self.visit_nodes(columns);
        if let Some(v) = on_error.as_deref() {
            self.visit_json_behavior(v);
        }
        if let Some(v) = alias {
            self.visit_alias(v);
        }
    }

    fn visit_json_table_column(&mut self, x: &protobuf::JsonTableColumn) {
        let protobuf::JsonTableColumn {
            coltype: _,
            name: _,
            type_name,
            pathspec,
            format,
            wrapper: _,
            quotes: _,
            columns,
            on_empty,
            on_error,
            location: _,
        } = x;
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
        if let Some(v) = pathspec.as_deref() {
            self.visit_json_table_path_spec(v);
        }
        if let Some(v) = format {
            self.visit_json_format(v);
        }
        self.visit_nodes(columns);
        if let Some(v) = on_empty.as_deref() {
            self.visit_json_behavior(v);
        }
        if let Some(v) = on_error.as_deref() {
            self.visit_json_behavior(v);
        }
    }

    fn visit_json_key_value(&mut self, x: &protobuf::JsonKeyValue) {
        let protobuf::JsonKeyValue { key, value } = x;
        self.visit_opt_box_node(key);
        if let Some(v) = value.as_deref() {
            self.visit_json_value_expr(v);
        }
    }

    fn visit_json_parse_expr(&mut self, x: &protobuf::JsonParseExpr) {
        let protobuf::JsonParseExpr {
            expr,
            output,
            unique_keys: _,
            location: _,
        } = x;
        if let Some(v) = expr.as_deref() {
            self.visit_json_value_expr(v);
        }
        if let Some(v) = output {
            self.visit_json_output(v);
        }
    }

    fn visit_json_scalar_expr(&mut self, x: &protobuf::JsonScalarExpr) {
        let protobuf::JsonScalarExpr {
            expr,
            output,
            location: _,
        } = x;
        self.visit_opt_box_node(expr);
        if let Some(v) = output {
            self.visit_json_output(v);
        }
    }

    fn visit_json_serialize_expr(&mut self, x: &protobuf::JsonSerializeExpr) {
        let protobuf::JsonSerializeExpr {
            expr,
            output,
            location: _,
        } = x;
        if let Some(v) = expr.as_deref() {
            self.visit_json_value_expr(v);
        }
        if let Some(v) = output {
            self.visit_json_output(v);
        }
    }

    fn visit_json_object_constructor(&mut self, x: &protobuf::JsonObjectConstructor) {
        let protobuf::JsonObjectConstructor {
            exprs,
            output,
            absent_on_null: _,
            unique: _,
            location: _,
        } = x;
        self.visit_nodes(exprs);
        if let Some(v) = output {
            self.visit_json_output(v);
        }
    }

    fn visit_json_array_constructor(&mut self, x: &protobuf::JsonArrayConstructor) {
        let protobuf::JsonArrayConstructor {
            exprs,
            output,
            absent_on_null: _,
            location: _,
        } = x;
        self.visit_nodes(exprs);
        if let Some(v) = output {
            self.visit_json_output(v);
        }
    }

    fn visit_json_array_query_constructor(&mut self, x: &protobuf::JsonArrayQueryConstructor) {
        let protobuf::JsonArrayQueryConstructor {
            query,
            output,
            format,
            absent_on_null: _,
            location: _,
        } = x;
        self.visit_opt_box_node(query);
        if let Some(v) = output {
            self.visit_json_output(v);
        }
        if let Some(v) = format {
            self.visit_json_format(v);
        }
    }

    fn visit_json_agg_constructor(&mut self, x: &protobuf::JsonAggConstructor) {
        let protobuf::JsonAggConstructor {
            output,
            agg_filter,
            agg_order,
            over,
            location: _,
        } = x;
        if let Some(v) = output {
            self.visit_json_output(v);
        }
        self.visit_opt_box_node(agg_filter);
        self.visit_nodes(agg_order);
        if let Some(v) = over.as_deref() {
            self.visit_window_def(v);
        }
    }

    fn visit_json_object_agg(&mut self, x: &protobuf::JsonObjectAgg) {
        let protobuf::JsonObjectAgg {
            constructor,
            arg,
            absent_on_null: _,
            unique: _,
        } = x;
        if let Some(v) = constructor.as_deref() {
            self.visit_json_agg_constructor(v);
        }
        if let Some(v) = arg.as_deref() {
            self.visit_json_key_value(v);
        }
    }

    fn visit_json_array_agg(&mut self, x: &protobuf::JsonArrayAgg) {
        let protobuf::JsonArrayAgg {
            constructor,
            arg,
            absent_on_null: _,
        } = x;
        if let Some(v) = constructor.as_deref() {
            self.visit_json_agg_constructor(v);
        }
        if let Some(v) = arg.as_deref() {
            self.visit_json_value_expr(v);
        }
    }

    fn visit_raw_stmt(&mut self, x: &protobuf::RawStmt) {
        let protobuf::RawStmt {
            stmt,
            stmt_location: _,
            stmt_len: _,
        } = x;
        self.visit_opt_box_node(stmt);
    }

    fn visit_set_operation_stmt(&mut self, x: &protobuf::SetOperationStmt) {
        let protobuf::SetOperationStmt {
            op: _,
            all: _,
            larg,
            rarg,
            col_types,
            col_typmods,
            col_collations,
            group_clauses,
        } = x;
        self.visit_opt_box_node(larg);
        self.visit_opt_box_node(rarg);
        self.visit_nodes(col_types);
        self.visit_nodes(col_typmods);
        self.visit_nodes(col_collations);
        self.visit_nodes(group_clauses);
    }

    fn visit_return_stmt(&mut self, x: &protobuf::ReturnStmt) {
        let protobuf::ReturnStmt { returnval } = x;
        self.visit_opt_box_node(returnval);
    }

    fn visit_pl_assign_stmt(&mut self, x: &protobuf::PlAssignStmt) {
        let protobuf::PlAssignStmt {
            name: _,
            indirection,
            nnames: _,
            val,
            location: _,
        } = x;
        self.visit_nodes(indirection);
        if let Some(v) = val.as_deref() {
            self.visit_select_stmt(v);
        }
    }

    fn visit_create_schema_stmt(&mut self, x: &protobuf::CreateSchemaStmt) {
        let protobuf::CreateSchemaStmt {
            schemaname: _,
            authrole,
            schema_elts,
            if_not_exists: _,
        } = x;
        if let Some(v) = authrole {
            self.visit_role_spec(v);
        }
        self.visit_nodes(schema_elts);
    }

    fn visit_alter_table_stmt(&mut self, x: &protobuf::AlterTableStmt) {
        let protobuf::AlterTableStmt {
            relation,
            cmds,
            objtype: _,
            missing_ok: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(cmds);
    }

    fn visit_alter_table_cmd(&mut self, x: &protobuf::AlterTableCmd) {
        let protobuf::AlterTableCmd {
            subtype: _,
            name: _,
            num: _,
            newowner,
            def,
            behavior: _,
            missing_ok: _,
            recurse: _,
        } = x;
        if let Some(v) = newowner {
            self.visit_role_spec(v);
        }
        self.visit_opt_box_node(def);
    }

    fn visit_at_alter_constraint(&mut self, x: &protobuf::AtAlterConstraint) {
        let protobuf::AtAlterConstraint {
            conname: _,
            alter_enforceability: _,
            is_enforced: _,
            alter_deferrability: _,
            deferrable: _,
            initdeferred: _,
            alter_inheritability: _,
            noinherit: _,
        } = x;
    }

    fn visit_replica_identity_stmt(&mut self, x: &protobuf::ReplicaIdentityStmt) {
        let protobuf::ReplicaIdentityStmt {
            identity_type: _,
            name: _,
        } = x;
    }

    fn visit_alter_collation_stmt(&mut self, x: &protobuf::AlterCollationStmt) {
        let protobuf::AlterCollationStmt { collname } = x;
        self.visit_nodes(collname);
    }

    fn visit_alter_domain_stmt(&mut self, x: &protobuf::AlterDomainStmt) {
        let protobuf::AlterDomainStmt {
            subtype: _,
            type_name,
            name: _,
            def,
            behavior: _,
            missing_ok: _,
        } = x;
        self.visit_nodes(type_name);
        self.visit_opt_box_node(def);
    }

    fn visit_grant_stmt(&mut self, x: &protobuf::GrantStmt) {
        let protobuf::GrantStmt {
            is_grant: _,
            targtype: _,
            objtype: _,
            objects,
            privileges,
            grantees,
            grant_option: _,
            grantor,
            behavior: _,
        } = x;
        self.visit_nodes(objects);
        self.visit_nodes(privileges);
        self.visit_nodes(grantees);
        if let Some(v) = grantor {
            self.visit_role_spec(v);
        }
    }

    fn visit_object_with_args(&mut self, x: &protobuf::ObjectWithArgs) {
        let protobuf::ObjectWithArgs {
            objname,
            objargs,
            objfuncargs,
            args_unspecified: _,
        } = x;
        self.visit_nodes(objname);
        self.visit_nodes(objargs);
        self.visit_nodes(objfuncargs);
    }

    fn visit_access_priv(&mut self, x: &protobuf::AccessPriv) {
        let protobuf::AccessPriv { priv_name: _, cols } = x;
        self.visit_nodes(cols);
    }

    fn visit_grant_role_stmt(&mut self, x: &protobuf::GrantRoleStmt) {
        let protobuf::GrantRoleStmt {
            granted_roles,
            grantee_roles,
            is_grant: _,
            opt,
            grantor,
            behavior: _,
        } = x;
        self.visit_nodes(granted_roles);
        self.visit_nodes(grantee_roles);
        self.visit_nodes(opt);
        if let Some(v) = grantor {
            self.visit_role_spec(v);
        }
    }

    fn visit_alter_default_privileges_stmt(&mut self, x: &protobuf::AlterDefaultPrivilegesStmt) {
        let protobuf::AlterDefaultPrivilegesStmt { options, action } = x;
        self.visit_nodes(options);
        if let Some(v) = action {
            self.visit_grant_stmt(v);
        }
    }

    fn visit_copy_stmt(&mut self, x: &protobuf::CopyStmt) {
        let protobuf::CopyStmt {
            relation,
            query,
            attlist,
            is_from: _,
            is_program: _,
            filename: _,
            options,
            where_clause,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(query);
        self.visit_nodes(attlist);
        self.visit_nodes(options);
        self.visit_opt_box_node(where_clause);
    }

    fn visit_variable_set_stmt(&mut self, x: &protobuf::VariableSetStmt) {
        let protobuf::VariableSetStmt {
            kind: _,
            name: _,
            args,
            jumble_args: _,
            is_local: _,
            location: _,
        } = x;
        self.visit_nodes(args);
    }

    fn visit_variable_show_stmt(&mut self, x: &protobuf::VariableShowStmt) {
        let protobuf::VariableShowStmt { name: _ } = x;
    }

    fn visit_create_stmt(&mut self, x: &protobuf::CreateStmt) {
        let protobuf::CreateStmt {
            relation,
            table_elts,
            inh_relations,
            partbound,
            partspec,
            of_typename,
            constraints,
            nnconstraints,
            options,
            oncommit: _,
            tablespacename: _,
            access_method: _,
            if_not_exists: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(table_elts);
        self.visit_nodes(inh_relations);
        if let Some(v) = partbound {
            self.visit_partition_bound_spec(v);
        }
        if let Some(v) = partspec {
            self.visit_partition_spec(v);
        }
        if let Some(v) = of_typename {
            self.visit_type_name(v);
        }
        self.visit_nodes(constraints);
        self.visit_nodes(nnconstraints);
        self.visit_nodes(options);
    }

    fn visit_constraint(&mut self, x: &protobuf::Constraint) {
        let protobuf::Constraint {
            contype: _,
            conname: _,
            deferrable: _,
            initdeferred: _,
            is_enforced: _,
            skip_validation: _,
            initially_valid: _,
            is_no_inherit: _,
            raw_expr,
            cooked_expr: _,
            generated_when: _,
            generated_kind: _,
            nulls_not_distinct: _,
            keys,
            without_overlaps: _,
            including,
            exclusions,
            options,
            indexname: _,
            indexspace: _,
            reset_default_tblspc: _,
            access_method: _,
            where_clause,
            pktable,
            fk_attrs,
            pk_attrs,
            fk_with_period: _,
            pk_with_period: _,
            fk_matchtype: _,
            fk_upd_action: _,
            fk_del_action: _,
            fk_del_set_cols,
            old_conpfeqop,
            old_pktable_oid: _,
            location: _,
        } = x;
        self.visit_opt_box_node(raw_expr);
        self.visit_nodes(keys);
        self.visit_nodes(including);
        self.visit_nodes(exclusions);
        self.visit_nodes(options);
        self.visit_opt_box_node(where_clause);
        if let Some(v) = pktable {
            self.visit_range_var(v);
        }
        self.visit_nodes(fk_attrs);
        self.visit_nodes(pk_attrs);
        self.visit_nodes(fk_del_set_cols);
        self.visit_nodes(old_conpfeqop);
    }

    fn visit_create_table_space_stmt(&mut self, x: &protobuf::CreateTableSpaceStmt) {
        let protobuf::CreateTableSpaceStmt {
            tablespacename: _,
            owner,
            location: _,
            options,
        } = x;
        if let Some(v) = owner {
            self.visit_role_spec(v);
        }
        self.visit_nodes(options);
    }

    fn visit_drop_table_space_stmt(&mut self, x: &protobuf::DropTableSpaceStmt) {
        let protobuf::DropTableSpaceStmt {
            tablespacename: _,
            missing_ok: _,
        } = x;
    }

    fn visit_alter_table_space_options_stmt(&mut self, x: &protobuf::AlterTableSpaceOptionsStmt) {
        let protobuf::AlterTableSpaceOptionsStmt {
            tablespacename: _,
            options,
            is_reset: _,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_table_move_all_stmt(&mut self, x: &protobuf::AlterTableMoveAllStmt) {
        let protobuf::AlterTableMoveAllStmt {
            orig_tablespacename: _,
            objtype: _,
            roles,
            new_tablespacename: _,
            nowait: _,
        } = x;
        self.visit_nodes(roles);
    }

    fn visit_create_extension_stmt(&mut self, x: &protobuf::CreateExtensionStmt) {
        let protobuf::CreateExtensionStmt {
            extname: _,
            if_not_exists: _,
            options,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_extension_stmt(&mut self, x: &protobuf::AlterExtensionStmt) {
        let protobuf::AlterExtensionStmt {
            extname: _,
            options,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_extension_contents_stmt(&mut self, x: &protobuf::AlterExtensionContentsStmt) {
        let protobuf::AlterExtensionContentsStmt {
            extname: _,
            action: _,
            objtype: _,
            object,
        } = x;
        self.visit_opt_box_node(object);
    }

    fn visit_create_fdw_stmt(&mut self, x: &protobuf::CreateFdwStmt) {
        let protobuf::CreateFdwStmt {
            fdwname: _,
            func_options,
            options,
        } = x;
        self.visit_nodes(func_options);
        self.visit_nodes(options);
    }

    fn visit_alter_fdw_stmt(&mut self, x: &protobuf::AlterFdwStmt) {
        let protobuf::AlterFdwStmt {
            fdwname: _,
            func_options,
            options,
        } = x;
        self.visit_nodes(func_options);
        self.visit_nodes(options);
    }

    fn visit_create_foreign_server_stmt(&mut self, x: &protobuf::CreateForeignServerStmt) {
        let protobuf::CreateForeignServerStmt {
            servername: _,
            servertype: _,
            version: _,
            fdwname: _,
            if_not_exists: _,
            options,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_foreign_server_stmt(&mut self, x: &protobuf::AlterForeignServerStmt) {
        let protobuf::AlterForeignServerStmt {
            servername: _,
            version: _,
            options,
            has_version: _,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_create_foreign_table_stmt(&mut self, x: &protobuf::CreateForeignTableStmt) {
        let protobuf::CreateForeignTableStmt {
            base_stmt,
            servername: _,
            options,
        } = x;
        if let Some(v) = base_stmt {
            self.visit_create_stmt(v);
        }
        self.visit_nodes(options);
    }

    fn visit_create_user_mapping_stmt(&mut self, x: &protobuf::CreateUserMappingStmt) {
        let protobuf::CreateUserMappingStmt {
            user,
            servername: _,
            if_not_exists: _,
            options,
        } = x;
        if let Some(v) = user {
            self.visit_role_spec(v);
        }
        self.visit_nodes(options);
    }

    fn visit_alter_user_mapping_stmt(&mut self, x: &protobuf::AlterUserMappingStmt) {
        let protobuf::AlterUserMappingStmt {
            user,
            servername: _,
            options,
        } = x;
        if let Some(v) = user {
            self.visit_role_spec(v);
        }
        self.visit_nodes(options);
    }

    fn visit_drop_user_mapping_stmt(&mut self, x: &protobuf::DropUserMappingStmt) {
        let protobuf::DropUserMappingStmt {
            user,
            servername: _,
            missing_ok: _,
        } = x;
        if let Some(v) = user {
            self.visit_role_spec(v);
        }
    }

    fn visit_import_foreign_schema_stmt(&mut self, x: &protobuf::ImportForeignSchemaStmt) {
        let protobuf::ImportForeignSchemaStmt {
            server_name: _,
            remote_schema: _,
            local_schema: _,
            list_type: _,
            table_list,
            options,
        } = x;
        self.visit_nodes(table_list);
        self.visit_nodes(options);
    }

    fn visit_create_policy_stmt(&mut self, x: &protobuf::CreatePolicyStmt) {
        let protobuf::CreatePolicyStmt {
            policy_name: _,
            table,
            cmd_name: _,
            permissive: _,
            roles,
            qual,
            with_check,
        } = x;
        if let Some(v) = table {
            self.visit_range_var(v);
        }
        self.visit_nodes(roles);
        self.visit_opt_box_node(qual);
        self.visit_opt_box_node(with_check);
    }

    fn visit_alter_policy_stmt(&mut self, x: &protobuf::AlterPolicyStmt) {
        let protobuf::AlterPolicyStmt {
            policy_name: _,
            table,
            roles,
            qual,
            with_check,
        } = x;
        if let Some(v) = table {
            self.visit_range_var(v);
        }
        self.visit_nodes(roles);
        self.visit_opt_box_node(qual);
        self.visit_opt_box_node(with_check);
    }

    fn visit_create_am_stmt(&mut self, x: &protobuf::CreateAmStmt) {
        let protobuf::CreateAmStmt {
            amname: _,
            handler_name,
            amtype: _,
        } = x;
        self.visit_nodes(handler_name);
    }

    fn visit_create_trig_stmt(&mut self, x: &protobuf::CreateTrigStmt) {
        let protobuf::CreateTrigStmt {
            replace: _,
            isconstraint: _,
            trigname: _,
            relation,
            funcname,
            args,
            row: _,
            timing: _,
            events: _,
            columns,
            when_clause,
            transition_rels,
            deferrable: _,
            initdeferred: _,
            constrrel,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(funcname);
        self.visit_nodes(args);
        self.visit_nodes(columns);
        self.visit_opt_box_node(when_clause);
        self.visit_nodes(transition_rels);
        if let Some(v) = constrrel {
            self.visit_range_var(v);
        }
    }

    fn visit_create_event_trig_stmt(&mut self, x: &protobuf::CreateEventTrigStmt) {
        let protobuf::CreateEventTrigStmt {
            trigname: _,
            eventname: _,
            whenclause,
            funcname,
        } = x;
        self.visit_nodes(whenclause);
        self.visit_nodes(funcname);
    }

    fn visit_alter_event_trig_stmt(&mut self, x: &protobuf::AlterEventTrigStmt) {
        let protobuf::AlterEventTrigStmt {
            trigname: _,
            tgenabled: _,
        } = x;
    }

    fn visit_create_p_lang_stmt(&mut self, x: &protobuf::CreatePLangStmt) {
        let protobuf::CreatePLangStmt {
            replace: _,
            plname: _,
            plhandler,
            plinline,
            plvalidator,
            pltrusted: _,
        } = x;
        self.visit_nodes(plhandler);
        self.visit_nodes(plinline);
        self.visit_nodes(plvalidator);
    }

    fn visit_create_role_stmt(&mut self, x: &protobuf::CreateRoleStmt) {
        let protobuf::CreateRoleStmt {
            stmt_type: _,
            role: _,
            options,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_role_stmt(&mut self, x: &protobuf::AlterRoleStmt) {
        let protobuf::AlterRoleStmt {
            role,
            options,
            action: _,
        } = x;
        if let Some(v) = role {
            self.visit_role_spec(v);
        }
        self.visit_nodes(options);
    }

    fn visit_alter_role_set_stmt(&mut self, x: &protobuf::AlterRoleSetStmt) {
        let protobuf::AlterRoleSetStmt {
            role,
            database: _,
            setstmt,
        } = x;
        if let Some(v) = role {
            self.visit_role_spec(v);
        }
        if let Some(v) = setstmt {
            self.visit_variable_set_stmt(v);
        }
    }

    fn visit_drop_role_stmt(&mut self, x: &protobuf::DropRoleStmt) {
        let protobuf::DropRoleStmt {
            roles,
            missing_ok: _,
        } = x;
        self.visit_nodes(roles);
    }

    fn visit_create_seq_stmt(&mut self, x: &protobuf::CreateSeqStmt) {
        let protobuf::CreateSeqStmt {
            sequence,
            options,
            owner_id: _,
            for_identity: _,
            if_not_exists: _,
        } = x;
        if let Some(v) = sequence {
            self.visit_range_var(v);
        }
        self.visit_nodes(options);
    }

    fn visit_alter_seq_stmt(&mut self, x: &protobuf::AlterSeqStmt) {
        let protobuf::AlterSeqStmt {
            sequence,
            options,
            for_identity: _,
            missing_ok: _,
        } = x;
        if let Some(v) = sequence {
            self.visit_range_var(v);
        }
        self.visit_nodes(options);
    }

    fn visit_define_stmt(&mut self, x: &protobuf::DefineStmt) {
        let protobuf::DefineStmt {
            kind: _,
            oldstyle: _,
            defnames,
            args,
            definition,
            if_not_exists: _,
            replace: _,
        } = x;
        self.visit_nodes(defnames);
        self.visit_nodes(args);
        self.visit_nodes(definition);
    }

    fn visit_create_domain_stmt(&mut self, x: &protobuf::CreateDomainStmt) {
        let protobuf::CreateDomainStmt {
            domainname,
            type_name,
            coll_clause,
            constraints,
        } = x;
        self.visit_nodes(domainname);
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
        if let Some(v) = coll_clause.as_deref() {
            self.visit_collate_clause(v);
        }
        self.visit_nodes(constraints);
    }

    fn visit_create_op_class_stmt(&mut self, x: &protobuf::CreateOpClassStmt) {
        let protobuf::CreateOpClassStmt {
            opclassname,
            opfamilyname,
            amname: _,
            datatype,
            items,
            is_default: _,
        } = x;
        self.visit_nodes(opclassname);
        self.visit_nodes(opfamilyname);
        if let Some(v) = datatype {
            self.visit_type_name(v);
        }
        self.visit_nodes(items);
    }

    fn visit_create_op_class_item(&mut self, x: &protobuf::CreateOpClassItem) {
        let protobuf::CreateOpClassItem {
            itemtype: _,
            name,
            number: _,
            order_family,
            class_args,
            storedtype,
        } = x;
        if let Some(v) = name {
            self.visit_object_with_args(v);
        }
        self.visit_nodes(order_family);
        self.visit_nodes(class_args);
        if let Some(v) = storedtype {
            self.visit_type_name(v);
        }
    }

    fn visit_create_op_family_stmt(&mut self, x: &protobuf::CreateOpFamilyStmt) {
        let protobuf::CreateOpFamilyStmt {
            opfamilyname,
            amname: _,
        } = x;
        self.visit_nodes(opfamilyname);
    }

    fn visit_alter_op_family_stmt(&mut self, x: &protobuf::AlterOpFamilyStmt) {
        let protobuf::AlterOpFamilyStmt {
            opfamilyname,
            amname: _,
            is_drop: _,
            items,
        } = x;
        self.visit_nodes(opfamilyname);
        self.visit_nodes(items);
    }

    fn visit_drop_stmt(&mut self, x: &protobuf::DropStmt) {
        let protobuf::DropStmt {
            objects,
            remove_type: _,
            behavior: _,
            missing_ok: _,
            concurrent: _,
        } = x;
        self.visit_nodes(objects);
    }

    fn visit_truncate_stmt(&mut self, x: &protobuf::TruncateStmt) {
        let protobuf::TruncateStmt {
            relations,
            restart_seqs: _,
            behavior: _,
        } = x;
        self.visit_nodes(relations);
    }

    fn visit_comment_stmt(&mut self, x: &protobuf::CommentStmt) {
        let protobuf::CommentStmt {
            objtype: _,
            object,
            comment: _,
        } = x;
        self.visit_opt_box_node(object);
    }

    fn visit_sec_label_stmt(&mut self, x: &protobuf::SecLabelStmt) {
        let protobuf::SecLabelStmt {
            objtype: _,
            object,
            provider: _,
            label: _,
        } = x;
        self.visit_opt_box_node(object);
    }

    fn visit_declare_cursor_stmt(&mut self, x: &protobuf::DeclareCursorStmt) {
        let protobuf::DeclareCursorStmt {
            portalname: _,
            options: _,
            query,
        } = x;
        self.visit_opt_box_node(query);
    }

    fn visit_close_portal_stmt(&mut self, x: &protobuf::ClosePortalStmt) {
        let protobuf::ClosePortalStmt { portalname: _ } = x;
    }

    fn visit_fetch_stmt(&mut self, x: &protobuf::FetchStmt) {
        let protobuf::FetchStmt {
            direction: _,
            how_many: _,
            portalname: _,
            ismove: _,
        } = x;
    }

    fn visit_index_stmt(&mut self, x: &protobuf::IndexStmt) {
        let protobuf::IndexStmt {
            idxname: _,
            relation,
            access_method: _,
            table_space: _,
            index_params,
            index_including_params,
            options,
            where_clause,
            exclude_op_names,
            idxcomment: _,
            index_oid: _,
            old_number: _,
            old_create_subid: _,
            old_first_relfilelocator_subid: _,
            unique: _,
            nulls_not_distinct: _,
            primary: _,
            isconstraint: _,
            iswithoutoverlaps: _,
            deferrable: _,
            initdeferred: _,
            transformed: _,
            concurrent: _,
            if_not_exists: _,
            reset_default_tblspc: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(index_params);
        self.visit_nodes(index_including_params);
        self.visit_nodes(options);
        self.visit_opt_box_node(where_clause);
        self.visit_nodes(exclude_op_names);
    }

    fn visit_create_stats_stmt(&mut self, x: &protobuf::CreateStatsStmt) {
        let protobuf::CreateStatsStmt {
            defnames,
            stat_types,
            exprs,
            relations,
            stxcomment: _,
            transformed: _,
            if_not_exists: _,
        } = x;
        self.visit_nodes(defnames);
        self.visit_nodes(stat_types);
        self.visit_nodes(exprs);
        self.visit_nodes(relations);
    }

    fn visit_stats_elem(&mut self, x: &protobuf::StatsElem) {
        let protobuf::StatsElem { name: _, expr } = x;
        self.visit_opt_box_node(expr);
    }

    fn visit_alter_stats_stmt(&mut self, x: &protobuf::AlterStatsStmt) {
        let protobuf::AlterStatsStmt {
            defnames,
            stxstattarget,
            missing_ok: _,
        } = x;
        self.visit_nodes(defnames);
        self.visit_opt_box_node(stxstattarget);
    }

    fn visit_create_function_stmt(&mut self, x: &protobuf::CreateFunctionStmt) {
        let protobuf::CreateFunctionStmt {
            is_procedure: _,
            replace: _,
            funcname,
            parameters,
            return_type,
            options,
            sql_body,
        } = x;
        self.visit_nodes(funcname);
        self.visit_nodes(parameters);
        if let Some(v) = return_type {
            self.visit_type_name(v);
        }
        self.visit_nodes(options);
        self.visit_opt_box_node(sql_body);
    }

    fn visit_function_parameter(&mut self, x: &protobuf::FunctionParameter) {
        let protobuf::FunctionParameter {
            name: _,
            arg_type,
            mode: _,
            defexpr,
            location: _,
        } = x;
        if let Some(v) = arg_type {
            self.visit_type_name(v);
        }
        self.visit_opt_box_node(defexpr);
    }

    fn visit_alter_function_stmt(&mut self, x: &protobuf::AlterFunctionStmt) {
        let protobuf::AlterFunctionStmt {
            objtype: _,
            func,
            actions,
        } = x;
        if let Some(v) = func {
            self.visit_object_with_args(v);
        }
        self.visit_nodes(actions);
    }

    fn visit_do_stmt(&mut self, x: &protobuf::DoStmt) {
        let protobuf::DoStmt { args } = x;
        self.visit_nodes(args);
    }

    fn visit_inline_code_block(&mut self, x: &protobuf::InlineCodeBlock) {
        let protobuf::InlineCodeBlock {
            source_text: _,
            lang_oid: _,
            lang_is_trusted: _,
            atomic: _,
        } = x;
    }

    fn visit_call_stmt(&mut self, x: &protobuf::CallStmt) {
        let protobuf::CallStmt {
            funccall,
            funcexpr,
            outargs,
        } = x;
        if let Some(v) = funccall.as_deref() {
            self.visit_func_call(v);
        }
        if let Some(v) = funcexpr.as_deref() {
            self.visit_func_expr(v);
        }
        self.visit_nodes(outargs);
    }

    fn visit_call_context(&mut self, x: &protobuf::CallContext) {
        let protobuf::CallContext { atomic: _ } = x;
    }

    fn visit_rename_stmt(&mut self, x: &protobuf::RenameStmt) {
        let protobuf::RenameStmt {
            rename_type: _,
            relation_type: _,
            relation,
            object,
            subname: _,
            newname: _,
            behavior: _,
            missing_ok: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(object);
    }

    fn visit_string(&mut self, x: &protobuf::String) {
        let protobuf::String { sval: _ } = x;
    }

    fn visit_alter_object_depends_stmt(&mut self, x: &protobuf::AlterObjectDependsStmt) {
        let protobuf::AlterObjectDependsStmt {
            object_type: _,
            relation,
            object,
            extname,
            remove: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(object);
        if let Some(v) = extname {
            self.visit_string(v);
        }
    }

    fn visit_alter_object_schema_stmt(&mut self, x: &protobuf::AlterObjectSchemaStmt) {
        let protobuf::AlterObjectSchemaStmt {
            object_type: _,
            relation,
            object,
            newschema: _,
            missing_ok: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(object);
    }

    fn visit_alter_owner_stmt(&mut self, x: &protobuf::AlterOwnerStmt) {
        let protobuf::AlterOwnerStmt {
            object_type: _,
            relation,
            object,
            newowner,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(object);
        if let Some(v) = newowner {
            self.visit_role_spec(v);
        }
    }

    fn visit_alter_operator_stmt(&mut self, x: &protobuf::AlterOperatorStmt) {
        let protobuf::AlterOperatorStmt { opername, options } = x;
        if let Some(v) = opername {
            self.visit_object_with_args(v);
        }
        self.visit_nodes(options);
    }

    fn visit_alter_type_stmt(&mut self, x: &protobuf::AlterTypeStmt) {
        let protobuf::AlterTypeStmt { type_name, options } = x;
        self.visit_nodes(type_name);
        self.visit_nodes(options);
    }

    fn visit_rule_stmt(&mut self, x: &protobuf::RuleStmt) {
        let protobuf::RuleStmt {
            relation,
            rulename: _,
            where_clause,
            event: _,
            instead: _,
            actions,
            replace: _,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(where_clause);
        self.visit_nodes(actions);
    }

    fn visit_notify_stmt(&mut self, x: &protobuf::NotifyStmt) {
        let protobuf::NotifyStmt {
            conditionname: _,
            payload: _,
            payload_location: _,
        } = x;
    }

    fn visit_listen_stmt(&mut self, x: &protobuf::ListenStmt) {
        let protobuf::ListenStmt { conditionname: _ } = x;
    }

    fn visit_unlisten_stmt(&mut self, x: &protobuf::UnlistenStmt) {
        let protobuf::UnlistenStmt { conditionname: _ } = x;
    }

    fn visit_transaction_stmt(&mut self, x: &protobuf::TransactionStmt) {
        let protobuf::TransactionStmt {
            kind: _,
            options,
            savepoint_name: _,
            gid: _,
            chain: _,
            location: _,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_composite_type_stmt(&mut self, x: &protobuf::CompositeTypeStmt) {
        let protobuf::CompositeTypeStmt {
            typevar,
            coldeflist,
        } = x;
        if let Some(v) = typevar {
            self.visit_range_var(v);
        }
        self.visit_nodes(coldeflist);
    }

    fn visit_create_enum_stmt(&mut self, x: &protobuf::CreateEnumStmt) {
        let protobuf::CreateEnumStmt { type_name, vals } = x;
        self.visit_nodes(type_name);
        self.visit_nodes(vals);
    }

    fn visit_create_range_stmt(&mut self, x: &protobuf::CreateRangeStmt) {
        let protobuf::CreateRangeStmt { type_name, params } = x;
        self.visit_nodes(type_name);
        self.visit_nodes(params);
    }

    fn visit_alter_enum_stmt(&mut self, x: &protobuf::AlterEnumStmt) {
        let protobuf::AlterEnumStmt {
            type_name,
            old_val: _,
            new_val: _,
            new_val_neighbor: _,
            new_val_is_after: _,
            skip_if_new_val_exists: _,
        } = x;
        self.visit_nodes(type_name);
    }

    fn visit_view_stmt(&mut self, x: &protobuf::ViewStmt) {
        let protobuf::ViewStmt {
            view,
            aliases,
            query,
            replace: _,
            options,
            with_check_option: _,
        } = x;
        if let Some(v) = view {
            self.visit_range_var(v);
        }
        self.visit_nodes(aliases);
        self.visit_opt_box_node(query);
        self.visit_nodes(options);
    }

    fn visit_load_stmt(&mut self, x: &protobuf::LoadStmt) {
        let protobuf::LoadStmt { filename: _ } = x;
    }

    fn visit_createdb_stmt(&mut self, x: &protobuf::CreatedbStmt) {
        let protobuf::CreatedbStmt { dbname: _, options } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_database_stmt(&mut self, x: &protobuf::AlterDatabaseStmt) {
        let protobuf::AlterDatabaseStmt { dbname: _, options } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_database_refresh_coll_stmt(
        &mut self,
        x: &protobuf::AlterDatabaseRefreshCollStmt,
    ) {
        let protobuf::AlterDatabaseRefreshCollStmt { dbname: _ } = x;
    }

    fn visit_alter_database_set_stmt(&mut self, x: &protobuf::AlterDatabaseSetStmt) {
        let protobuf::AlterDatabaseSetStmt { dbname: _, setstmt } = x;
        if let Some(v) = setstmt {
            self.visit_variable_set_stmt(v);
        }
    }

    fn visit_dropdb_stmt(&mut self, x: &protobuf::DropdbStmt) {
        let protobuf::DropdbStmt {
            dbname: _,
            missing_ok: _,
            options,
        } = x;
        self.visit_nodes(options);
    }

    fn visit_alter_system_stmt(&mut self, x: &protobuf::AlterSystemStmt) {
        let protobuf::AlterSystemStmt { setstmt } = x;
        if let Some(v) = setstmt {
            self.visit_variable_set_stmt(v);
        }
    }

    fn visit_cluster_stmt(&mut self, x: &protobuf::ClusterStmt) {
        let protobuf::ClusterStmt {
            relation,
            indexname: _,
            params,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(params);
    }

    fn visit_vacuum_stmt(&mut self, x: &protobuf::VacuumStmt) {
        let protobuf::VacuumStmt {
            options,
            rels,
            is_vacuumcmd: _,
        } = x;
        self.visit_nodes(options);
        self.visit_nodes(rels);
    }

    fn visit_vacuum_relation(&mut self, x: &protobuf::VacuumRelation) {
        let protobuf::VacuumRelation {
            relation,
            oid: _,
            va_cols,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(va_cols);
    }

    fn visit_explain_stmt(&mut self, x: &protobuf::ExplainStmt) {
        let protobuf::ExplainStmt { query, options } = x;
        self.visit_opt_box_node(query);
        self.visit_nodes(options);
    }

    fn visit_create_table_as_stmt(&mut self, x: &protobuf::CreateTableAsStmt) {
        let protobuf::CreateTableAsStmt {
            query,
            into,
            objtype: _,
            is_select_into: _,
            if_not_exists: _,
        } = x;
        self.visit_opt_box_node(query);
        if let Some(v) = into.as_deref() {
            self.visit_into_clause(v);
        }
    }

    fn visit_refresh_mat_view_stmt(&mut self, x: &protobuf::RefreshMatViewStmt) {
        let protobuf::RefreshMatViewStmt {
            concurrent: _,
            skip_data: _,
            relation,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
    }

    fn visit_check_point_stmt(&mut self, x: &protobuf::CheckPointStmt) {
        let protobuf::CheckPointStmt {} = x;
    }

    fn visit_discard_stmt(&mut self, x: &protobuf::DiscardStmt) {
        let protobuf::DiscardStmt { target: _ } = x;
    }

    fn visit_lock_stmt(&mut self, x: &protobuf::LockStmt) {
        let protobuf::LockStmt {
            relations,
            mode: _,
            nowait: _,
        } = x;
        self.visit_nodes(relations);
    }

    fn visit_constraints_set_stmt(&mut self, x: &protobuf::ConstraintsSetStmt) {
        let protobuf::ConstraintsSetStmt {
            constraints,
            deferred: _,
        } = x;
        self.visit_nodes(constraints);
    }

    fn visit_reindex_stmt(&mut self, x: &protobuf::ReindexStmt) {
        let protobuf::ReindexStmt {
            kind: _,
            relation,
            name: _,
            params,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_nodes(params);
    }

    fn visit_create_conversion_stmt(&mut self, x: &protobuf::CreateConversionStmt) {
        let protobuf::CreateConversionStmt {
            conversion_name,
            for_encoding_name: _,
            to_encoding_name: _,
            func_name,
            def: _,
        } = x;
        self.visit_nodes(conversion_name);
        self.visit_nodes(func_name);
    }

    fn visit_create_cast_stmt(&mut self, x: &protobuf::CreateCastStmt) {
        let protobuf::CreateCastStmt {
            sourcetype,
            targettype,
            func,
            context: _,
            inout: _,
        } = x;
        if let Some(v) = sourcetype {
            self.visit_type_name(v);
        }
        if let Some(v) = targettype {
            self.visit_type_name(v);
        }
        if let Some(v) = func {
            self.visit_object_with_args(v);
        }
    }

    fn visit_create_transform_stmt(&mut self, x: &protobuf::CreateTransformStmt) {
        let protobuf::CreateTransformStmt {
            replace: _,
            type_name,
            lang: _,
            fromsql,
            tosql,
        } = x;
        if let Some(v) = type_name {
            self.visit_type_name(v);
        }
        if let Some(v) = fromsql {
            self.visit_object_with_args(v);
        }
        if let Some(v) = tosql {
            self.visit_object_with_args(v);
        }
    }

    fn visit_prepare_stmt(&mut self, x: &protobuf::PrepareStmt) {
        let protobuf::PrepareStmt {
            name: _,
            argtypes,
            query,
        } = x;
        self.visit_nodes(argtypes);
        self.visit_opt_box_node(query);
    }

    fn visit_execute_stmt(&mut self, x: &protobuf::ExecuteStmt) {
        let protobuf::ExecuteStmt { name: _, params } = x;
        self.visit_nodes(params);
    }

    fn visit_deallocate_stmt(&mut self, x: &protobuf::DeallocateStmt) {
        let protobuf::DeallocateStmt {
            name: _,
            isall: _,
            location: _,
        } = x;
    }

    fn visit_drop_owned_stmt(&mut self, x: &protobuf::DropOwnedStmt) {
        let protobuf::DropOwnedStmt { roles, behavior: _ } = x;
        self.visit_nodes(roles);
    }

    fn visit_reassign_owned_stmt(&mut self, x: &protobuf::ReassignOwnedStmt) {
        let protobuf::ReassignOwnedStmt { roles, newrole } = x;
        self.visit_nodes(roles);
        if let Some(v) = newrole {
            self.visit_role_spec(v);
        }
    }

    fn visit_alter_ts_dictionary_stmt(&mut self, x: &protobuf::AlterTsDictionaryStmt) {
        let protobuf::AlterTsDictionaryStmt { dictname, options } = x;
        self.visit_nodes(dictname);
        self.visit_nodes(options);
    }

    fn visit_alter_ts_configuration_stmt(&mut self, x: &protobuf::AlterTsConfigurationStmt) {
        let protobuf::AlterTsConfigurationStmt {
            kind: _,
            cfgname,
            tokentype,
            dicts,
            r#override: _,
            replace: _,
            missing_ok: _,
        } = x;
        self.visit_nodes(cfgname);
        self.visit_nodes(tokentype);
        self.visit_nodes(dicts);
    }

    fn visit_publication_table(&mut self, x: &protobuf::PublicationTable) {
        let protobuf::PublicationTable {
            relation,
            where_clause,
            columns,
        } = x;
        if let Some(v) = relation {
            self.visit_range_var(v);
        }
        self.visit_opt_box_node(where_clause);
        self.visit_nodes(columns);
    }

    fn visit_publication_obj_spec(&mut self, x: &protobuf::PublicationObjSpec) {
        let protobuf::PublicationObjSpec {
            pubobjtype: _,
            name: _,
            pubtable,
            location: _,
        } = x;
        if let Some(v) = pubtable.as_deref() {
            self.visit_publication_table(v);
        }
    }

    fn visit_create_publication_stmt(&mut self, x: &protobuf::CreatePublicationStmt) {
        let protobuf::CreatePublicationStmt {
            pubname: _,
            options,
            pubobjects,
            for_all_tables: _,
        } = x;
        self.visit_nodes(options);
        self.visit_nodes(pubobjects);
    }

    fn visit_alter_publication_stmt(&mut self, x: &protobuf::AlterPublicationStmt) {
        let protobuf::AlterPublicationStmt {
            pubname: _,
            options,
            pubobjects,
            for_all_tables: _,
            action: _,
        } = x;
        self.visit_nodes(options);
        self.visit_nodes(pubobjects);
    }

    fn visit_create_subscription_stmt(&mut self, x: &protobuf::CreateSubscriptionStmt) {
        let protobuf::CreateSubscriptionStmt {
            subname: _,
            conninfo: _,
            publication,
            options,
            conninfo_location: _,
        } = x;
        self.visit_nodes(publication);
        self.visit_nodes(options);
    }

    fn visit_alter_subscription_stmt(&mut self, x: &protobuf::AlterSubscriptionStmt) {
        let protobuf::AlterSubscriptionStmt {
            kind: _,
            subname: _,
            conninfo: _,
            publication,
            options,
            conninfo_location: _,
        } = x;
        self.visit_nodes(publication);
        self.visit_nodes(options);
    }

    fn visit_drop_subscription_stmt(&mut self, x: &protobuf::DropSubscriptionStmt) {
        let protobuf::DropSubscriptionStmt {
            subname: _,
            missing_ok: _,
            behavior: _,
        } = x;
    }

    fn visit_integer(&mut self, x: &protobuf::Integer) {
        let protobuf::Integer { ival: _ } = x;
    }

    fn visit_float(&mut self, x: &protobuf::Float) {
        let protobuf::Float { fval: _ } = x;
    }

    fn visit_boolean(&mut self, x: &protobuf::Boolean) {
        let protobuf::Boolean { boolval: _ } = x;
    }

    fn visit_bit_string(&mut self, x: &protobuf::BitString) {
        let protobuf::BitString { bsval: _ } = x;
    }

    fn visit_list(&mut self, x: &protobuf::List) {
        let protobuf::List { items } = x;
        self.visit_nodes(items);
    }

    fn visit_int_list(&mut self, x: &protobuf::IntList) {
        let protobuf::IntList { items } = x;
        self.visit_nodes(items);
    }

    fn visit_oid_list(&mut self, x: &protobuf::OidList) {
        let protobuf::OidList { items } = x;
        self.visit_nodes(items);
    }

    fn visit_a_const(&mut self, x: &protobuf::AConst) {
        let protobuf::AConst {
            isnull: _,
            location: _,
            val: _,
        } = x;
    }

    fn visit_node_enum(&mut self, node: &NodeEnum) {
        match node {
            NodeEnum::Alias(v) => self.visit_alias(v),
            NodeEnum::RangeVar(v) => self.visit_range_var(v),
            NodeEnum::TableFunc(v) => self.visit_table_func(v),
            NodeEnum::IntoClause(v) => self.visit_into_clause(v),
            NodeEnum::Var(v) => self.visit_var(v),
            NodeEnum::Param(v) => self.visit_param(v),
            NodeEnum::Aggref(v) => self.visit_aggref(v),
            NodeEnum::GroupingFunc(v) => self.visit_grouping_func(v),
            NodeEnum::WindowFunc(v) => self.visit_window_func(v),
            NodeEnum::WindowFuncRunCondition(v) => self.visit_window_func_run_condition(v),
            NodeEnum::MergeSupportFunc(v) => self.visit_merge_support_func(v),
            NodeEnum::SubscriptingRef(v) => self.visit_subscripting_ref(v),
            NodeEnum::FuncExpr(v) => self.visit_func_expr(v),
            NodeEnum::NamedArgExpr(v) => self.visit_named_arg_expr(v),
            NodeEnum::OpExpr(v) => self.visit_op_expr(v),
            NodeEnum::DistinctExpr(v) => self.visit_distinct_expr(v),
            NodeEnum::NullIfExpr(v) => self.visit_null_if_expr(v),
            NodeEnum::ScalarArrayOpExpr(v) => self.visit_scalar_array_op_expr(v),
            NodeEnum::BoolExpr(v) => self.visit_bool_expr(v),
            NodeEnum::SubLink(v) => self.visit_sub_link(v),
            NodeEnum::SubPlan(v) => self.visit_sub_plan(v),
            NodeEnum::AlternativeSubPlan(v) => self.visit_alternative_sub_plan(v),
            NodeEnum::FieldSelect(v) => self.visit_field_select(v),
            NodeEnum::FieldStore(v) => self.visit_field_store(v),
            NodeEnum::RelabelType(v) => self.visit_relabel_type(v),
            NodeEnum::CoerceViaIo(v) => self.visit_coerce_via_io(v),
            NodeEnum::ArrayCoerceExpr(v) => self.visit_array_coerce_expr(v),
            NodeEnum::ConvertRowtypeExpr(v) => self.visit_convert_rowtype_expr(v),
            NodeEnum::CollateExpr(v) => self.visit_collate_expr(v),
            NodeEnum::CaseExpr(v) => self.visit_case_expr(v),
            NodeEnum::CaseWhen(v) => self.visit_case_when(v),
            NodeEnum::CaseTestExpr(v) => self.visit_case_test_expr(v),
            NodeEnum::ArrayExpr(v) => self.visit_array_expr(v),
            NodeEnum::RowExpr(v) => self.visit_row_expr(v),
            NodeEnum::RowCompareExpr(v) => self.visit_row_compare_expr(v),
            NodeEnum::CoalesceExpr(v) => self.visit_coalesce_expr(v),
            NodeEnum::MinMaxExpr(v) => self.visit_min_max_expr(v),
            NodeEnum::SqlvalueFunction(v) => self.visit_sql_value_function(v),
            NodeEnum::XmlExpr(v) => self.visit_xml_expr(v),
            NodeEnum::JsonFormat(v) => self.visit_json_format(v),
            NodeEnum::JsonReturning(v) => self.visit_json_returning(v),
            NodeEnum::JsonValueExpr(v) => self.visit_json_value_expr(v),
            NodeEnum::JsonConstructorExpr(v) => self.visit_json_constructor_expr(v),
            NodeEnum::JsonIsPredicate(v) => self.visit_json_is_predicate(v),
            NodeEnum::JsonBehavior(v) => self.visit_json_behavior(v),
            NodeEnum::JsonExpr(v) => self.visit_json_expr(v),
            NodeEnum::JsonTablePath(v) => self.visit_json_table_path(v),
            NodeEnum::JsonTablePathScan(v) => self.visit_json_table_path_scan(v),
            NodeEnum::JsonTableSiblingJoin(v) => self.visit_json_table_sibling_join(v),
            NodeEnum::NullTest(v) => self.visit_null_test(v),
            NodeEnum::BooleanTest(v) => self.visit_boolean_test(v),
            NodeEnum::MergeAction(v) => self.visit_merge_action(v),
            NodeEnum::CoerceToDomain(v) => self.visit_coerce_to_domain(v),
            NodeEnum::CoerceToDomainValue(v) => self.visit_coerce_to_domain_value(v),
            NodeEnum::SetToDefault(v) => self.visit_set_to_default(v),
            NodeEnum::CurrentOfExpr(v) => self.visit_current_of_expr(v),
            NodeEnum::NextValueExpr(v) => self.visit_next_value_expr(v),
            NodeEnum::InferenceElem(v) => self.visit_inference_elem(v),
            NodeEnum::ReturningExpr(v) => self.visit_returning_expr(v),
            NodeEnum::TargetEntry(v) => self.visit_target_entry(v),
            NodeEnum::RangeTblRef(v) => self.visit_range_tbl_ref(v),
            NodeEnum::JoinExpr(v) => self.visit_join_expr(v),
            NodeEnum::FromExpr(v) => self.visit_from_expr(v),
            NodeEnum::OnConflictExpr(v) => self.visit_on_conflict_expr(v),
            NodeEnum::Query(v) => self.visit_query(v),
            NodeEnum::TypeName(v) => self.visit_type_name(v),
            NodeEnum::ColumnRef(v) => self.visit_column_ref(v),
            NodeEnum::ParamRef(v) => self.visit_param_ref(v),
            NodeEnum::AExpr(v) => self.visit_a_expr(v),
            NodeEnum::TypeCast(v) => self.visit_type_cast(v),
            NodeEnum::CollateClause(v) => self.visit_collate_clause(v),
            NodeEnum::RoleSpec(v) => self.visit_role_spec(v),
            NodeEnum::FuncCall(v) => self.visit_func_call(v),
            NodeEnum::AStar(v) => self.visit_a_star(v),
            NodeEnum::AIndices(v) => self.visit_a_indices(v),
            NodeEnum::AIndirection(v) => self.visit_a_indirection(v),
            NodeEnum::AArrayExpr(v) => self.visit_a_array_expr(v),
            NodeEnum::ResTarget(v) => self.visit_res_target(v),
            NodeEnum::MultiAssignRef(v) => self.visit_multi_assign_ref(v),
            NodeEnum::SortBy(v) => self.visit_sort_by(v),
            NodeEnum::WindowDef(v) => self.visit_window_def(v),
            NodeEnum::RangeSubselect(v) => self.visit_range_subselect(v),
            NodeEnum::RangeFunction(v) => self.visit_range_function(v),
            NodeEnum::RangeTableFunc(v) => self.visit_range_table_func(v),
            NodeEnum::RangeTableFuncCol(v) => self.visit_range_table_func_col(v),
            NodeEnum::RangeTableSample(v) => self.visit_range_table_sample(v),
            NodeEnum::ColumnDef(v) => self.visit_column_def(v),
            NodeEnum::TableLikeClause(v) => self.visit_table_like_clause(v),
            NodeEnum::IndexElem(v) => self.visit_index_elem(v),
            NodeEnum::DefElem(v) => self.visit_def_elem(v),
            NodeEnum::LockingClause(v) => self.visit_locking_clause(v),
            NodeEnum::XmlSerialize(v) => self.visit_xml_serialize(v),
            NodeEnum::PartitionElem(v) => self.visit_partition_elem(v),
            NodeEnum::PartitionSpec(v) => self.visit_partition_spec(v),
            NodeEnum::PartitionBoundSpec(v) => self.visit_partition_bound_spec(v),
            NodeEnum::PartitionRangeDatum(v) => self.visit_partition_range_datum(v),
            NodeEnum::PartitionCmd(v) => self.visit_partition_cmd(v),
            NodeEnum::RangeTblEntry(v) => self.visit_range_tbl_entry(v),
            NodeEnum::RtepermissionInfo(v) => self.visit_rte_permission_info(v),
            NodeEnum::RangeTblFunction(v) => self.visit_range_tbl_function(v),
            NodeEnum::TableSampleClause(v) => self.visit_table_sample_clause(v),
            NodeEnum::WithCheckOption(v) => self.visit_with_check_option(v),
            NodeEnum::SortGroupClause(v) => self.visit_sort_group_clause(v),
            NodeEnum::GroupingSet(v) => self.visit_grouping_set(v),
            NodeEnum::WindowClause(v) => self.visit_window_clause(v),
            NodeEnum::RowMarkClause(v) => self.visit_row_mark_clause(v),
            NodeEnum::WithClause(v) => self.visit_with_clause(v),
            NodeEnum::InferClause(v) => self.visit_infer_clause(v),
            NodeEnum::OnConflictClause(v) => self.visit_on_conflict_clause(v),
            NodeEnum::CtesearchClause(v) => self.visit_cte_search_clause(v),
            NodeEnum::CtecycleClause(v) => self.visit_cte_cycle_clause(v),
            NodeEnum::CommonTableExpr(v) => self.visit_common_table_expr(v),
            NodeEnum::MergeWhenClause(v) => self.visit_merge_when_clause(v),
            NodeEnum::ReturningOption(v) => self.visit_returning_option(v),
            NodeEnum::ReturningClause(v) => self.visit_returning_clause(v),
            NodeEnum::TriggerTransition(v) => self.visit_trigger_transition(v),
            NodeEnum::JsonOutput(v) => self.visit_json_output(v),
            NodeEnum::JsonArgument(v) => self.visit_json_argument(v),
            NodeEnum::JsonFuncExpr(v) => self.visit_json_func_expr(v),
            NodeEnum::JsonTablePathSpec(v) => self.visit_json_table_path_spec(v),
            NodeEnum::JsonTable(v) => self.visit_json_table(v),
            NodeEnum::JsonTableColumn(v) => self.visit_json_table_column(v),
            NodeEnum::JsonKeyValue(v) => self.visit_json_key_value(v),
            NodeEnum::JsonParseExpr(v) => self.visit_json_parse_expr(v),
            NodeEnum::JsonScalarExpr(v) => self.visit_json_scalar_expr(v),
            NodeEnum::JsonSerializeExpr(v) => self.visit_json_serialize_expr(v),
            NodeEnum::JsonObjectConstructor(v) => self.visit_json_object_constructor(v),
            NodeEnum::JsonArrayConstructor(v) => self.visit_json_array_constructor(v),
            NodeEnum::JsonArrayQueryConstructor(v) => self.visit_json_array_query_constructor(v),
            NodeEnum::JsonAggConstructor(v) => self.visit_json_agg_constructor(v),
            NodeEnum::JsonObjectAgg(v) => self.visit_json_object_agg(v),
            NodeEnum::JsonArrayAgg(v) => self.visit_json_array_agg(v),
            NodeEnum::RawStmt(v) => self.visit_raw_stmt(v),
            NodeEnum::InsertStmt(v) => self.visit_insert_stmt(v),
            NodeEnum::DeleteStmt(v) => self.visit_delete_stmt(v),
            NodeEnum::UpdateStmt(v) => self.visit_update_stmt(v),
            NodeEnum::MergeStmt(v) => self.visit_merge_stmt(v),
            NodeEnum::SelectStmt(v) => self.visit_select_stmt(v),
            NodeEnum::SetOperationStmt(v) => self.visit_set_operation_stmt(v),
            NodeEnum::ReturnStmt(v) => self.visit_return_stmt(v),
            NodeEnum::PlassignStmt(v) => self.visit_pl_assign_stmt(v),
            NodeEnum::CreateSchemaStmt(v) => self.visit_create_schema_stmt(v),
            NodeEnum::AlterTableStmt(v) => self.visit_alter_table_stmt(v),
            NodeEnum::AlterTableCmd(v) => self.visit_alter_table_cmd(v),
            NodeEnum::AtalterConstraint(v) => self.visit_at_alter_constraint(v),
            NodeEnum::ReplicaIdentityStmt(v) => self.visit_replica_identity_stmt(v),
            NodeEnum::AlterCollationStmt(v) => self.visit_alter_collation_stmt(v),
            NodeEnum::AlterDomainStmt(v) => self.visit_alter_domain_stmt(v),
            NodeEnum::GrantStmt(v) => self.visit_grant_stmt(v),
            NodeEnum::ObjectWithArgs(v) => self.visit_object_with_args(v),
            NodeEnum::AccessPriv(v) => self.visit_access_priv(v),
            NodeEnum::GrantRoleStmt(v) => self.visit_grant_role_stmt(v),
            NodeEnum::AlterDefaultPrivilegesStmt(v) => self.visit_alter_default_privileges_stmt(v),
            NodeEnum::CopyStmt(v) => self.visit_copy_stmt(v),
            NodeEnum::VariableSetStmt(v) => self.visit_variable_set_stmt(v),
            NodeEnum::VariableShowStmt(v) => self.visit_variable_show_stmt(v),
            NodeEnum::CreateStmt(v) => self.visit_create_stmt(v),
            NodeEnum::Constraint(v) => self.visit_constraint(v),
            NodeEnum::CreateTableSpaceStmt(v) => self.visit_create_table_space_stmt(v),
            NodeEnum::DropTableSpaceStmt(v) => self.visit_drop_table_space_stmt(v),
            NodeEnum::AlterTableSpaceOptionsStmt(v) => self.visit_alter_table_space_options_stmt(v),
            NodeEnum::AlterTableMoveAllStmt(v) => self.visit_alter_table_move_all_stmt(v),
            NodeEnum::CreateExtensionStmt(v) => self.visit_create_extension_stmt(v),
            NodeEnum::AlterExtensionStmt(v) => self.visit_alter_extension_stmt(v),
            NodeEnum::AlterExtensionContentsStmt(v) => self.visit_alter_extension_contents_stmt(v),
            NodeEnum::CreateFdwStmt(v) => self.visit_create_fdw_stmt(v),
            NodeEnum::AlterFdwStmt(v) => self.visit_alter_fdw_stmt(v),
            NodeEnum::CreateForeignServerStmt(v) => self.visit_create_foreign_server_stmt(v),
            NodeEnum::AlterForeignServerStmt(v) => self.visit_alter_foreign_server_stmt(v),
            NodeEnum::CreateForeignTableStmt(v) => self.visit_create_foreign_table_stmt(v),
            NodeEnum::CreateUserMappingStmt(v) => self.visit_create_user_mapping_stmt(v),
            NodeEnum::AlterUserMappingStmt(v) => self.visit_alter_user_mapping_stmt(v),
            NodeEnum::DropUserMappingStmt(v) => self.visit_drop_user_mapping_stmt(v),
            NodeEnum::ImportForeignSchemaStmt(v) => self.visit_import_foreign_schema_stmt(v),
            NodeEnum::CreatePolicyStmt(v) => self.visit_create_policy_stmt(v),
            NodeEnum::AlterPolicyStmt(v) => self.visit_alter_policy_stmt(v),
            NodeEnum::CreateAmStmt(v) => self.visit_create_am_stmt(v),
            NodeEnum::CreateTrigStmt(v) => self.visit_create_trig_stmt(v),
            NodeEnum::CreateEventTrigStmt(v) => self.visit_create_event_trig_stmt(v),
            NodeEnum::AlterEventTrigStmt(v) => self.visit_alter_event_trig_stmt(v),
            NodeEnum::CreatePlangStmt(v) => self.visit_create_p_lang_stmt(v),
            NodeEnum::CreateRoleStmt(v) => self.visit_create_role_stmt(v),
            NodeEnum::AlterRoleStmt(v) => self.visit_alter_role_stmt(v),
            NodeEnum::AlterRoleSetStmt(v) => self.visit_alter_role_set_stmt(v),
            NodeEnum::DropRoleStmt(v) => self.visit_drop_role_stmt(v),
            NodeEnum::CreateSeqStmt(v) => self.visit_create_seq_stmt(v),
            NodeEnum::AlterSeqStmt(v) => self.visit_alter_seq_stmt(v),
            NodeEnum::DefineStmt(v) => self.visit_define_stmt(v),
            NodeEnum::CreateDomainStmt(v) => self.visit_create_domain_stmt(v),
            NodeEnum::CreateOpClassStmt(v) => self.visit_create_op_class_stmt(v),
            NodeEnum::CreateOpClassItem(v) => self.visit_create_op_class_item(v),
            NodeEnum::CreateOpFamilyStmt(v) => self.visit_create_op_family_stmt(v),
            NodeEnum::AlterOpFamilyStmt(v) => self.visit_alter_op_family_stmt(v),
            NodeEnum::DropStmt(v) => self.visit_drop_stmt(v),
            NodeEnum::TruncateStmt(v) => self.visit_truncate_stmt(v),
            NodeEnum::CommentStmt(v) => self.visit_comment_stmt(v),
            NodeEnum::SecLabelStmt(v) => self.visit_sec_label_stmt(v),
            NodeEnum::DeclareCursorStmt(v) => self.visit_declare_cursor_stmt(v),
            NodeEnum::ClosePortalStmt(v) => self.visit_close_portal_stmt(v),
            NodeEnum::FetchStmt(v) => self.visit_fetch_stmt(v),
            NodeEnum::IndexStmt(v) => self.visit_index_stmt(v),
            NodeEnum::CreateStatsStmt(v) => self.visit_create_stats_stmt(v),
            NodeEnum::StatsElem(v) => self.visit_stats_elem(v),
            NodeEnum::AlterStatsStmt(v) => self.visit_alter_stats_stmt(v),
            NodeEnum::CreateFunctionStmt(v) => self.visit_create_function_stmt(v),
            NodeEnum::FunctionParameter(v) => self.visit_function_parameter(v),
            NodeEnum::AlterFunctionStmt(v) => self.visit_alter_function_stmt(v),
            NodeEnum::DoStmt(v) => self.visit_do_stmt(v),
            NodeEnum::InlineCodeBlock(v) => self.visit_inline_code_block(v),
            NodeEnum::CallStmt(v) => self.visit_call_stmt(v),
            NodeEnum::CallContext(v) => self.visit_call_context(v),
            NodeEnum::RenameStmt(v) => self.visit_rename_stmt(v),
            NodeEnum::AlterObjectDependsStmt(v) => self.visit_alter_object_depends_stmt(v),
            NodeEnum::AlterObjectSchemaStmt(v) => self.visit_alter_object_schema_stmt(v),
            NodeEnum::AlterOwnerStmt(v) => self.visit_alter_owner_stmt(v),
            NodeEnum::AlterOperatorStmt(v) => self.visit_alter_operator_stmt(v),
            NodeEnum::AlterTypeStmt(v) => self.visit_alter_type_stmt(v),
            NodeEnum::RuleStmt(v) => self.visit_rule_stmt(v),
            NodeEnum::NotifyStmt(v) => self.visit_notify_stmt(v),
            NodeEnum::ListenStmt(v) => self.visit_listen_stmt(v),
            NodeEnum::UnlistenStmt(v) => self.visit_unlisten_stmt(v),
            NodeEnum::TransactionStmt(v) => self.visit_transaction_stmt(v),
            NodeEnum::CompositeTypeStmt(v) => self.visit_composite_type_stmt(v),
            NodeEnum::CreateEnumStmt(v) => self.visit_create_enum_stmt(v),
            NodeEnum::CreateRangeStmt(v) => self.visit_create_range_stmt(v),
            NodeEnum::AlterEnumStmt(v) => self.visit_alter_enum_stmt(v),
            NodeEnum::ViewStmt(v) => self.visit_view_stmt(v),
            NodeEnum::LoadStmt(v) => self.visit_load_stmt(v),
            NodeEnum::CreatedbStmt(v) => self.visit_createdb_stmt(v),
            NodeEnum::AlterDatabaseStmt(v) => self.visit_alter_database_stmt(v),
            NodeEnum::AlterDatabaseRefreshCollStmt(v) => {
                self.visit_alter_database_refresh_coll_stmt(v)
            }
            NodeEnum::AlterDatabaseSetStmt(v) => self.visit_alter_database_set_stmt(v),
            NodeEnum::DropdbStmt(v) => self.visit_dropdb_stmt(v),
            NodeEnum::AlterSystemStmt(v) => self.visit_alter_system_stmt(v),
            NodeEnum::ClusterStmt(v) => self.visit_cluster_stmt(v),
            NodeEnum::VacuumStmt(v) => self.visit_vacuum_stmt(v),
            NodeEnum::VacuumRelation(v) => self.visit_vacuum_relation(v),
            NodeEnum::ExplainStmt(v) => self.visit_explain_stmt(v),
            NodeEnum::CreateTableAsStmt(v) => self.visit_create_table_as_stmt(v),
            NodeEnum::RefreshMatViewStmt(v) => self.visit_refresh_mat_view_stmt(v),
            NodeEnum::CheckPointStmt(v) => self.visit_check_point_stmt(v),
            NodeEnum::DiscardStmt(v) => self.visit_discard_stmt(v),
            NodeEnum::LockStmt(v) => self.visit_lock_stmt(v),
            NodeEnum::ConstraintsSetStmt(v) => self.visit_constraints_set_stmt(v),
            NodeEnum::ReindexStmt(v) => self.visit_reindex_stmt(v),
            NodeEnum::CreateConversionStmt(v) => self.visit_create_conversion_stmt(v),
            NodeEnum::CreateCastStmt(v) => self.visit_create_cast_stmt(v),
            NodeEnum::CreateTransformStmt(v) => self.visit_create_transform_stmt(v),
            NodeEnum::PrepareStmt(v) => self.visit_prepare_stmt(v),
            NodeEnum::ExecuteStmt(v) => self.visit_execute_stmt(v),
            NodeEnum::DeallocateStmt(v) => self.visit_deallocate_stmt(v),
            NodeEnum::DropOwnedStmt(v) => self.visit_drop_owned_stmt(v),
            NodeEnum::ReassignOwnedStmt(v) => self.visit_reassign_owned_stmt(v),
            NodeEnum::AlterTsdictionaryStmt(v) => self.visit_alter_ts_dictionary_stmt(v),
            NodeEnum::AlterTsconfigurationStmt(v) => self.visit_alter_ts_configuration_stmt(v),
            NodeEnum::PublicationTable(v) => self.visit_publication_table(v),
            NodeEnum::PublicationObjSpec(v) => self.visit_publication_obj_spec(v),
            NodeEnum::CreatePublicationStmt(v) => self.visit_create_publication_stmt(v),
            NodeEnum::AlterPublicationStmt(v) => self.visit_alter_publication_stmt(v),
            NodeEnum::CreateSubscriptionStmt(v) => self.visit_create_subscription_stmt(v),
            NodeEnum::AlterSubscriptionStmt(v) => self.visit_alter_subscription_stmt(v),
            NodeEnum::DropSubscriptionStmt(v) => self.visit_drop_subscription_stmt(v),
            NodeEnum::Integer(v) => self.visit_integer(v),
            NodeEnum::Float(v) => self.visit_float(v),
            NodeEnum::Boolean(v) => self.visit_boolean(v),
            NodeEnum::String(v) => self.visit_string(v),
            NodeEnum::BitString(v) => self.visit_bit_string(v),
            NodeEnum::List(v) => self.visit_list(v),
            NodeEnum::IntList(v) => self.visit_int_list(v),
            NodeEnum::OidList(v) => self.visit_oid_list(v),
            NodeEnum::AConst(v) => self.visit_a_const(v),
        }
    }
}

struct RangeVarCollector {
    scope: Vec<String>,
    out: Vec<(String, String)>,
}

impl Visitor for RangeVarCollector {
    fn on_range_var(&mut self, r: &protobuf::RangeVar) {
        if r.schemaname.is_empty() && self.scope.iter().any(|c| c == &r.relname) {
            return;
        }
        let schema = if r.schemaname.is_empty() {
            "public".to_string()
        } else {
            r.schemaname.clone()
        };
        self.out.push((schema, r.relname.clone()));
    }

    fn push_cte(&mut self, name: &str) {
        self.scope.push(name.to_string());
    }

    fn scope_len(&self) -> usize {
        self.scope.len()
    }

    fn truncate_scope(&mut self, len: usize) {
        self.scope.truncate(len);
    }
}

struct ColumnRefCollector<'a> {
    out: &'a mut Vec<String>,
}

impl Visitor for ColumnRefCollector<'_> {
    fn on_column_ref(&mut self, c: &protobuf::ColumnRef) {
        if let Some(last) = c.fields.last()
            && let Some(NodeEnum::String(s)) = last.node.as_ref()
        {
            self.out.push(s.sval.clone());
        }
    }
}

fn string_items(nodes: &[protobuf::Node]) -> Option<Vec<String>> {
    nodes
        .iter()
        .map(|n| match n.node.as_ref() {
            Some(NodeEnum::String(s)) => Some(s.sval.clone()),
            _ => None,
        })
        .collect()
}

struct FuncCallCollector {
    out: Vec<(String, String, usize)>,
}

impl Visitor for FuncCallCollector {
    fn on_func_call(&mut self, f: &protobuf::FuncCall) {
        let Some(names) = string_items(&f.funcname) else {
            return;
        };
        match names.as_slice() {
            [name] => self
                .out
                .push(("public".to_string(), name.clone(), f.args.len())),
            [schema, name] => self.out.push((schema.clone(), name.clone(), f.args.len())),
            _ => {}
        }
    }
}

struct TypeNameCollector {
    out: Vec<(String, String)>,
}

impl Visitor for TypeNameCollector {
    fn on_type_name(&mut self, t: &protobuf::TypeName) {
        let Some(names) = string_items(&t.names) else {
            return;
        };
        match names.as_slice() {
            [name] => self.out.push(("public".to_string(), name.clone())),
            [schema, name] => self.out.push((schema.clone(), name.clone())),
            _ => {}
        }
    }
}
