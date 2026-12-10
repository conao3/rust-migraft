leanfran::lean! {
    /// The verified core: schema IR, normalization, diff, apply semantics, lock and hazard classification.
    pub mod model;
    r#"
    def keyLt : List String → List String → Bool
      | [], [] => false
      | [], _ :: _ => true
      | _ :: _, [] => false
      | a :: as, b :: bs => if a = b then keyLt as bs else decide (a < b)

    theorem keyLt_irrefl : ∀ k, keyLt k k = false
      | [] => rfl
      | a :: as => by simp [keyLt, keyLt_irrefl as]

    theorem keyLt_trans : ∀ a b c, keyLt a b = true → keyLt b c = true → keyLt a c = true
      | [], [], _, h, _ => by simp [keyLt] at h
      | [], _ :: _, [], _, h => by simp [keyLt] at h
      | [], _ :: _, _ :: _, _, _ => rfl
      | _ :: _, [], _, h, _ => by simp [keyLt] at h
      | _ :: _, _ :: _, [], _, h => by simp [keyLt] at h
      | x :: xs, y :: ys, z :: zs, h1, h2 => by
        simp only [keyLt] at *
        by_cases hxy : x = y
        · subst hxy
          by_cases hxz : x = z
          · subst hxz; simp at *; exact keyLt_trans xs ys zs h1 h2
          · simp [hxz] at *; exact h2
        · simp [hxy] at h1
          by_cases hyz : y = z
          · subst hyz; simp [hxy, h1]
          · simp [hyz] at h2
            have := String.lt_trans h1 h2
            have hxz : x ≠ z := fun e => by subst e; exact String.lt_irrefl _ this
            simp [hxz, this]

    theorem keyLt_total : ∀ a b, a ≠ b → keyLt a b = true ∨ keyLt b a = true
      | [], [], h => absurd rfl h
      | [], _ :: _, _ => Or.inl rfl
      | _ :: _, [], _ => Or.inr rfl
      | x :: xs, y :: ys, h => by
        simp only [keyLt]
        by_cases hxy : x = y
        · subst hxy
          have : xs ≠ ys := fun e => h (by rw [e])
          simp; exact keyLt_total xs ys this
        · have hyx : y ≠ x := fun e => hxy e.symm
          simp [hxy, hyx]
          rcases Std.lt_trichotomy x y with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd h1 hxy
          · exact Or.inr h1

    theorem keyLt_ne {a b} (h : keyLt a b = true) : a ≠ b := by
      intro e; subst e; simp [keyLt_irrefl] at h

    theorem keyLt_asymm {a b} (h : keyLt a b = true) : keyLt b a = false := by
      cases h2 : keyLt b a
      · rfl
      · have := keyLt_trans a b a h h2; simp [keyLt_irrefl] at this

    section Keyed
    variable {α : Type} (key : α → List String)

    def lookup (k : List String) : List α → Option α
      | [] => none
      | x :: xs => if key x = k then some x else lookup k xs

    def insertK (x : α) : List α → List α
      | [] => [x]
      | y :: ys => if keyLt (key x) (key y) then x :: y :: ys else y :: insertK x ys

    def eraseK (k : List String) (l : List α) : List α := l.filter (fun y => key y != k)

    def setK (k : List String) : Option α → List α → List α
      | none, l => eraseK key k l
      | some x, l => insertK key x (eraseK key k l)

    def sortedK : List α → Bool
      | x :: y :: rest => keyLt (key x) (key y) && sortedK (y :: rest)
      | _ => true

    def Sorted (l : List α) : Prop := l.Pairwise (fun x y => keyLt (key x) (key y) = true)

    def normK (l : List α) : List α :=
      l.foldl (fun acc x => if (lookup key (key x) acc).isSome then acc else insertK key x acc) []
    end Keyed

    section KeyedLemmas
    variable {α : Type} {key : α → List String}

    theorem lookup_key {k : List String} : ∀ {l : List α} {x}, lookup key k l = some x → key x = k
      | [], _, h => by simp [lookup] at h
      | y :: ys, x, h => by
        unfold lookup at h
        split at h
        · cases h; assumption
        · exact lookup_key h

    theorem lookup_mem {k : List String} : ∀ {l : List α} {x}, lookup key k l = some x → x ∈ l
      | [], _, h => by simp [lookup] at h
      | y :: ys, x, h => by
        unfold lookup at h
        split at h
        · cases h; simp
        · exact List.mem_cons_of_mem _ (lookup_mem h)

    theorem lookup_eq_none {k : List String} : ∀ {l : List α}, (∀ y ∈ l, key y ≠ k) → lookup key k l = none
      | [], _ => rfl
      | y :: ys, h => by
        simp only [lookup, h y (by simp), ite_false]
        exact lookup_eq_none (fun z hz => h z (by simp [hz]))

    theorem lookup_none_iff {k : List String} {l : List α} : lookup key k l = none ↔ ∀ y ∈ l, key y ≠ k := by
      constructor
      · intro h
        induction l with
        | nil => simp
        | cons y ys ih =>
          unfold lookup at h
          split at h
          · cases h
          · intro z hz
            rcases List.mem_cons.mp hz with e | e
            · subst e; assumption
            · exact ih h z e
      · exact lookup_eq_none

    theorem sortedK_iff : ∀ {l : List α}, sortedK key l = true ↔ Sorted key l
      | [] => by simp [sortedK, Sorted]
      | [x] => by simp [sortedK, Sorted]
      | x :: y :: rest => by
        have ih := @sortedK_iff (y :: rest)
        simp only [sortedK, Bool.and_eq_true, ih, Sorted]
        constructor
        · rintro ⟨hxy, hr⟩
          refine List.Pairwise.cons ?_ hr
          intro z hz
          rcases List.mem_cons.mp hz with e | e
          · subst e; exact hxy
          · exact keyLt_trans _ _ _ hxy (List.rel_of_pairwise_cons hr e)
        · intro h
          exact ⟨List.rel_of_pairwise_cons h (by simp), h.of_cons⟩

    theorem Sorted.tail {x : α} {l : List α} (h : Sorted key (x :: l)) : Sorted key l := List.Pairwise.of_cons h

    theorem Sorted.head_lt {x y : α} {l : List α} (h : Sorted key (x :: l)) (hy : y ∈ l) : keyLt (key x) (key y) = true :=
      List.rel_of_pairwise_cons h hy

    theorem lookup_sorted_mem : ∀ {l : List α} {x}, Sorted key l → x ∈ l → lookup key (key x) l = some x
      | [], _, _, h => by simp at h
      | y :: ys, x, hs, hx => by
        rcases List.mem_cons.mp hx with e | e
        · subst e; simp [lookup]
        · have hlt := hs.head_lt e
          simp [lookup, keyLt_ne hlt]
          exact lookup_sorted_mem hs.tail e

    theorem lookup_eraseK (k k' : List String) : ∀ (l : List α),
        lookup key k' (eraseK key k l) = if k' = k then none else lookup key k' l
      | [] => by simp [eraseK, lookup]
      | y :: ys => by
        have ih := lookup_eraseK k k' ys
        by_cases hy : key y = k
        · have e1 : eraseK key k (y :: ys) = eraseK key k ys := by simp [eraseK, hy]
          rw [e1, ih]
          by_cases hk : k' = k
          · simp [hk]
          · have : key y ≠ k' := by rw [hy]; exact Ne.symm hk
            simp [hk, lookup, this]
        · have e1 : eraseK key k (y :: ys) = y :: eraseK key k ys := by simp [eraseK, hy]
          rw [e1]
          by_cases hk : k' = k
          · subst hk; simp [lookup, hy, ih]
          · simp only [lookup]; split <;> simp_all

    theorem sorted_eraseK (k : List String) {l : List α} (h : Sorted key l) : Sorted key (eraseK key k l) :=
      List.Pairwise.filter _ h

    theorem lookup_insertK (x : α) (k : List String) : ∀ (l : List α), lookup key (key x) l = none →
        lookup key k (insertK key x l) = if k = key x then some x else lookup key k l
      | [], _ => by
        by_cases hk : k = key x
        · subst hk; simp [insertK, lookup]
        · simp [insertK, lookup, hk, Ne.symm hk]
      | y :: ys, hn => by
        have hy : key y ≠ key x := by
          intro e; simp [lookup, e] at hn
        have hn' : lookup key (key x) ys = none := by simp [lookup, hy] at hn; exact hn
        unfold insertK
        split
        · by_cases hk : k = key x
          · subst hk; simp [lookup]
          · simp [lookup, hk, Ne.symm hk]
        · have ih := lookup_insertK x k ys hn'
          by_cases hk : k = key y
          · subst hk; simp [lookup, hy]
          · simp only [lookup, Ne.symm hk, ite_false]; exact ih

    theorem sorted_insertK (x : α) : ∀ {l : List α}, Sorted key l → lookup key (key x) l = none →
        Sorted key (insertK key x l)
      | [], _, _ => by simp [insertK, Sorted]
      | y :: ys, hs, hn => by
        have hy : key y ≠ key x := by
          intro e; simp [lookup, e] at hn
        have hn' : lookup key (key x) ys = none := by simp [lookup, hy] at hn; exact hn
        unfold insertK
        split
        · rename_i hlt
          refine List.Pairwise.cons ?_ hs
          intro z hz
          rcases List.mem_cons.mp hz with e | e
          · subst e; exact hlt
          · exact keyLt_trans _ _ _ hlt (hs.head_lt e)
        · rename_i hlt
          have hyx : keyLt (key y) (key x) = true := by
            rcases keyLt_total (key x) (key y) (Ne.symm hy) with h | h
            · simp [h] at hlt
            · exact h
          refine List.Pairwise.cons ?_ (sorted_insertK x hs.tail hn')
          intro z hz
          have : z = x ∨ z ∈ ys := by
            clear hlt hyx hs hn hn'
            induction ys with
            | nil => simpa [insertK] using hz
            | cons w ws ih =>
              unfold insertK at hz
              split at hz
              · simpa using hz
              · rcases List.mem_cons.mp hz with e | e
                · exact Or.inr (by simp [e])
                · rcases ih e with e' | e'
                  · exact Or.inl e'
                  · exact Or.inr (by simp [e'])
          rcases this with e | e
          · subst e; exact hyx
          · exact hs.head_lt e

    theorem lookup_setK (k k' : List String) (v : Option α) (l : List α) (hv : ∀ x, v = some x → key x = k) :
        lookup key k' (setK key k v l) = if k' = k then v else lookup key k' l := by
      cases v with
      | none => simp [setK, lookup_eraseK]
      | some x =>
        have hx := hv x rfl
        simp only [setK]
        rw [lookup_insertK x k' _ (by rw [hx, lookup_eraseK]; simp)]
        rw [lookup_eraseK, hx]
        by_cases hk : k' = k <;> simp [hk]

    theorem sorted_setK (k : List String) (v : Option α) {l : List α} (h : Sorted key l) (hv : ∀ x, v = some x → key x = k) :
        Sorted key (setK key k v l) := by
      cases v with
      | none => exact sorted_eraseK k h
      | some x =>
        have hx := hv x rfl
        exact sorted_insertK x (sorted_eraseK k h) (by rw [hx, lookup_eraseK]; simp)

    theorem sorted_ext : ∀ {l1 l2 : List α}, Sorted key l1 → Sorted key l2 →
        (∀ k, lookup key k l1 = lookup key k l2) → l1 = l2
      | [], [], _, _, _ => rfl
      | [], y :: ys, _, _, h => by have := h (key y); simp [lookup] at this
      | x :: xs, [], _, _, h => by have := h (key x); simp [lookup] at this
      | x :: xs, y :: ys, h1, h2, h => by
        have e1 : lookup key (key x) (x :: xs) = some x := by simp [lookup]
        have e2 : lookup key (key y) (y :: ys) = some y := by simp [lookup]
        have hx : x ∈ y :: ys := lookup_mem ((h (key x)).symm.trans e1)
        have hy : y ∈ x :: xs := lookup_mem ((h (key y)).trans e2)
        have hxy : x = y := by
          rcases List.mem_cons.mp hx with e | e
          · exact e
          rcases List.mem_cons.mp hy with e' | e'
          · exact e'.symm
          have a := h2.head_lt e
          have b := h1.head_lt e'
          have := keyLt_trans _ _ _ a b
          simp [keyLt_irrefl] at this
        subst hxy
        congr
        apply sorted_ext h1.tail h2.tail
        intro k
        have hk := h k
        by_cases e : key x = k
        · subst e
          rw [lookup_eq_none (fun z hz => Ne.symm (keyLt_ne (h1.head_lt hz))),
              lookup_eq_none (fun z hz => Ne.symm (keyLt_ne (h2.head_lt hz)))]
        · simpa [lookup, e] using hk

    theorem setK_lookup_self {k : List String} {l : List α} {x : α} (hs : Sorted key l) (h : lookup key k l = some x) :
        setK key k (some x) l = l := by
      have hx := lookup_key h
      apply sorted_ext (sorted_setK k _ hs (by intro y e; cases e; exact hx)) hs
      intro k'
      rw [lookup_setK k k' _ _ (by intro y e; cases e; exact hx)]
      by_cases e : k' = k
      · subst e; simp [h]
      · simp [e]

    theorem setK_setK {k : List String} {v w : Option α} {l : List α} (hs : Sorted key l)
        (hv : ∀ x, v = some x → key x = k) (hw : ∀ x, w = some x → key x = k) :
        setK key k w (setK key k v l) = setK key k w l := by
      apply sorted_ext (sorted_setK k _ (sorted_setK k _ hs hv) hw) (sorted_setK k _ hs hw)
      intro k'
      rw [lookup_setK k k' _ _ hw, lookup_setK k k' _ _ hv, lookup_setK k k' _ _ hw]
      by_cases e : k' = k <;> simp [e]

    theorem sorted_normK (l : List α) : Sorted key (normK key l) := by
      unfold normK
      suffices ∀ acc, Sorted key acc → Sorted key (l.foldl (fun acc x => if (lookup key (key x) acc).isSome then acc else insertK key x acc) acc) from
        this [] List.Pairwise.nil
      induction l with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split
        · exact h
        · rename_i hn
          exact sorted_insertK x h (by simpa using hn)

    theorem insertK_append_of_lt (x : α) : ∀ (l : List α), (∀ y ∈ l, keyLt (key y) (key x) = true) →
        insertK key x l = l ++ [x]
      | [], _ => rfl
      | y :: ys, h => by
        have hyx := h y (by simp)
        simp [insertK, keyLt_asymm hyx]
        exact insertK_append_of_lt x ys (fun z hz => h z (by simp [hz]))

    theorem normK_sorted {l : List α} (h : Sorted key l) : normK key l = l := by
      unfold normK
      suffices ∀ acc, Sorted key (acc ++ l) → l.foldl (fun acc x => if (lookup key (key x) acc).isSome then acc else insertK key x acc) acc = acc ++ l by
        simpa using this [] (by simpa using h)
      clear h
      induction l with
      | nil => intro acc _; simp
      | cons x xs ih =>
        intro acc h
        have hlt : ∀ y ∈ acc, keyLt (key y) (key x) = true := by
          intro y hy
          exact (List.pairwise_append.mp h).2.2 y hy x (by simp)
        simp only [List.foldl_cons]
        have hn : lookup key (key x) acc = none := lookup_eq_none (fun y hy => keyLt_ne (hlt y hy))
        rw [hn]
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        rw [insertK_append_of_lt x acc hlt]
        have := ih (acc ++ [x]) (by simpa using h)
        simpa using this
    end KeyedLemmas

    structure EnumDef where
      schema : String
      name : String
      values : List String
      deriving DecidableEq, Repr

    /-- `typeRef` is the key of the enum that the column type names (alone or as an array), or `[]`. -/
    structure ColumnDef where
      name : String
      dataType : String
      nullable : Bool
      defaultExpr : Option String
      typeRef : List String
      /-- The expression of a stored generated column. -/
      generated : Option String
      deriving DecidableEq, Repr

    inductive ConstraintKind where
      | primaryKey (columns : List String)
      | unique (columns : List String)
      | foreignKey (columns : List String) (refSchema refTable : String) (refColumns : List String) (onDelete onUpdate : String)
      | check (expr : String)
      deriving DecidableEq, Repr

    structure ConstraintDef where
      name : String
      kind : ConstraintKind
      deriving DecidableEq, Repr

    structure TableDef where
      schema : String
      name : String
      columns : List ColumnDef
      constraints : List ConstraintDef
      deriving DecidableEq, Repr

    structure IndexDef where
      schema : String
      table : String
      name : String
      unique : Bool
      method : String
      items : List String
      whereClause : Option String
      deriving DecidableEq, Repr

    /-- A standalone sequence; `options` is the full option clause, valid in `CREATE SEQUENCE` and `ALTER SEQUENCE`. -/
    structure SequenceDef where
      schema : String
      name : String
      options : String
      deriving DecidableEq, Repr

    /-- A function identified by its argument types `args`. `signature` holds what `CREATE OR REPLACE` cannot
        change (parameters and result type), `definition` the whole `CREATE FUNCTION` statement. A function
        whose signature names a table, or whose SQL body reads one, is created after the tables (`afterTables`). -/
    structure FunctionDef where
      schema : String
      name : String
      args : String
      signature : String
      definition : String
      afterTables : Bool
      deriving DecidableEq, Repr

    /-- A view; `rank` orders views after the views they read, `definition` is the `CREATE VIEW` statement. -/
    structure ViewDef where
      rank : String
      schema : String
      name : String
      definition : String
      deriving DecidableEq, Repr

    /-- A trigger on a table; `function` is the key of the function it executes. -/
    structure TriggerDef where
      schema : String
      table : String
      name : String
      function : List String
      definition : String
      deriving DecidableEq, Repr

    structure Schema where
      schemas : List String
      enums : List EnumDef
      sequences : List SequenceDef
      tables : List TableDef
      indexes : List IndexDef
      functions : List FunctionDef
      views : List ViewDef
      triggers : List TriggerDef
      deriving DecidableEq, Repr

    /-- A column converted while its enum is created again: cast through `text` to `dataType`, after dropping
        its default when `dropDefault`, and then given `defaultExpr`. -/
    structure EnumColumn where
      schema : String
      table : String
      column : String
      dataType : String
      dropDefault : Bool
      defaultExpr : Option String
      deriving DecidableEq, Repr

    inductive MigrationOp where
      | createSchema (name : String)
      | dropSchema (name : String)
      | createEnum (enum : EnumDef)
      | addEnumValue (schema name value : String)
      | recreateEnum (enum : EnumDef) (columns : List EnumColumn)
      | dropEnum (schema name : String)
      | createSequence (sequence : SequenceDef)
      | alterSequence (sequence : SequenceDef)
      | dropSequence (schema name : String)
      | createTable (table : TableDef)
      | dropTable (schema name : String)
      | addColumn (schema table : String) (column : ColumnDef)
      | dropColumn (schema table column : String)
      | alterColumnType (schema table : String) (column : ColumnDef)
      | setColumnDefault (schema table column expr : String)
      | dropColumnDefault (schema table column : String)
      | setColumnNotNull (schema table column : String) (online : Bool)
      | dropColumnNotNull (schema table column : String)
      | setColumnExpression (schema table column expr : String)
      | dropColumnExpression (schema table column : String)
      | addConstraint (schema table : String) (constraint : ConstraintDef) (notValid : Bool)
      | validateConstraint (schema table name : String)
      | dropConstraint (schema table name : String)
      | createIndex (index : IndexDef) (concurrently : Bool)
      | dropIndex (schema name : String) (concurrently : Bool)
      | createFunction (function : FunctionDef)
      | replaceFunction (function : FunctionDef)
      | dropFunction (schema name args : String) (late : Bool)
      | createView (view : ViewDef)
      | dropViews (views : List ViewDef)
      | createTrigger (trigger : TriggerDef)
      | dropTrigger (schema table name : String)
      deriving DecidableEq, Repr

    def nameKey (n : String) : List String := [n]
    def enumKey (e : EnumDef) : List String := [e.schema, e.name]
    def columnKey (c : ColumnDef) : List String := [c.name]
    def constraintKey (c : ConstraintDef) : List String := [c.name]
    def tableKey (t : TableDef) : List String := [t.schema, t.name]
    def indexKey (i : IndexDef) : List String := [i.schema, i.name]
    def sequenceKey (q : SequenceDef) : List String := [q.schema, q.name]
    def functionKey (f : FunctionDef) : List String := [f.schema, f.name, f.args]
    def viewKey (v : ViewDef) : List String := [v.rank, v.schema, v.name]
    def triggerKey (t : TriggerDef) : List String := [t.schema, t.table, t.name]

    def nodupB : List String → Bool
      | [] => true
      | x :: xs => !xs.contains x && nodupB xs

    def tableWellFormed (t : TableDef) : Bool :=
      sortedK columnKey t.columns && sortedK constraintKey t.constraints

    def wellFormed (s : Schema) : Bool :=
      sortedK nameKey s.schemas && sortedK enumKey s.enums && s.enums.all (fun e => nodupB e.values) &&
        sortedK tableKey s.tables && s.tables.all tableWellFormed && sortedK indexKey s.indexes &&
        sortedK sequenceKey s.sequences && sortedK functionKey s.functions && sortedK viewKey s.views &&
        sortedK triggerKey s.triggers

    def WellFormed (s : Schema) : Prop := wellFormed s = true

    def dedupFrom (seen : List String) : List String → List String
      | [] => []
      | x :: xs => if seen.contains x then dedupFrom seen xs else x :: dedupFrom (x :: seen) xs

    def dedup (l : List String) : List String := dedupFrom [] l

    def normalizeTable (t : TableDef) : TableDef :=
      { t with columns := normK columnKey t.columns, constraints := normK constraintKey t.constraints }

    def normalizeEnum (e : EnumDef) : EnumDef := { e with values := dedup e.values }

    def normalizeSchema (s : Schema) : Schema :=
      { schemas := normK nameKey s.schemas
        enums := normK enumKey (s.enums.map normalizeEnum)
        sequences := normK sequenceKey s.sequences
        tables := normK tableKey (s.tables.map normalizeTable)
        indexes := normK indexKey s.indexes
        functions := normK functionKey s.functions
        views := normK viewKey s.views
        triggers := normK triggerKey s.triggers }

    def editColumn (t : TableDef) (column : String) (f : ColumnDef → ColumnDef) : Except String TableDef :=
      match lookup columnKey [column] t.columns with
      | none => .error "column does not exist"
      | some c => .ok { t with columns := setK columnKey [column] (some (f c)) t.columns }

    def tableStep (op : MigrationOp) (t : TableDef) : Except String TableDef :=
      match op with
      | .addColumn _ _ c =>
        if (lookup columnKey [c.name] t.columns).isSome then .error "column already exists"
        else .ok { t with columns := setK columnKey [c.name] (some c) t.columns }
      | .dropColumn _ _ n =>
        if (lookup columnKey [n] t.columns).isSome then .ok { t with columns := setK columnKey [n] none t.columns }
        else .error "column does not exist"
      | .alterColumnType _ _ col => editColumn t col.name fun c => { c with dataType := col.dataType, typeRef := col.typeRef }
      | .setColumnDefault _ _ n e => editColumn t n fun c => { c with defaultExpr := some e }
      | .dropColumnDefault _ _ n => editColumn t n fun c => { c with defaultExpr := none }
      | .setColumnNotNull _ _ n _ => editColumn t n fun c => { c with nullable := false }
      | .dropColumnNotNull _ _ n => editColumn t n fun c => { c with nullable := true }
      | .setColumnExpression _ _ n e => editColumn t n fun c => { c with generated := some e }
      | .dropColumnExpression _ _ n => editColumn t n fun c => { c with generated := none }
      | .addConstraint _ _ c _ =>
        if (lookup constraintKey [c.name] t.constraints).isSome then .error "constraint already exists"
        else .ok { t with constraints := setK constraintKey [c.name] (some c) t.constraints }
      | .validateConstraint _ _ n =>
        if (lookup constraintKey [n] t.constraints).isSome then .ok t else .error "constraint does not exist"
      | .dropConstraint _ _ n =>
        if (lookup constraintKey [n] t.constraints).isSome then .ok { t with constraints := setK constraintKey [n] none t.constraints }
        else .error "constraint does not exist"
      | _ => .error "not a table operation"

    def editTable (s : Schema) (schema name : String) (f : TableDef → Except String TableDef) : Except String Schema :=
      match lookup tableKey [schema, name] s.tables with
      | none => .error "table does not exist"
      | some t => (f t).map fun t' => { s with tables := setK tableKey [schema, name] (some t') s.tables }

    def applyOp (s : Schema) (op : MigrationOp) : Except String Schema :=
      match op with
      | .createSchema n =>
        if (lookup nameKey [n] s.schemas).isSome then .error "schema already exists"
        else .ok { s with schemas := setK nameKey [n] (some n) s.schemas }
      | .dropSchema n =>
        if (lookup nameKey [n] s.schemas).isSome then .ok { s with schemas := setK nameKey [n] none s.schemas }
        else .error "schema does not exist"
      | .createEnum e =>
        if (lookup enumKey (enumKey e) s.enums).isSome then .error "type already exists"
        else .ok { s with enums := setK enumKey (enumKey e) (some e) s.enums }
      | .addEnumValue sc n v =>
        match lookup enumKey [sc, n] s.enums with
        | none => .error "type does not exist"
        | some e =>
          if e.values.contains v then .error "enum label already exists"
          else .ok { s with enums := setK enumKey [sc, n] (some { e with values := e.values ++ [v] }) s.enums }
      | .recreateEnum e _ =>
        if (lookup enumKey (enumKey e) s.enums).isSome then .ok { s with enums := setK enumKey (enumKey e) (some e) s.enums }
        else .error "type does not exist"
      | .dropEnum sc n =>
        if (lookup enumKey [sc, n] s.enums).isSome then .ok { s with enums := setK enumKey [sc, n] none s.enums }
        else .error "type does not exist"
      | .createSequence q =>
        if (lookup sequenceKey (sequenceKey q) s.sequences).isSome then .error "relation already exists"
        else .ok { s with sequences := setK sequenceKey (sequenceKey q) (some q) s.sequences }
      | .alterSequence q =>
        if (lookup sequenceKey (sequenceKey q) s.sequences).isSome then
          .ok { s with sequences := setK sequenceKey (sequenceKey q) (some q) s.sequences }
        else .error "sequence does not exist"
      | .dropSequence sc n =>
        if (lookup sequenceKey [sc, n] s.sequences).isSome then .ok { s with sequences := setK sequenceKey [sc, n] none s.sequences }
        else .error "sequence does not exist"
      | .createFunction f =>
        if (lookup functionKey (functionKey f) s.functions).isSome then .error "function already exists"
        else .ok { s with functions := setK functionKey (functionKey f) (some f) s.functions }
      | .replaceFunction f =>
        if (lookup functionKey (functionKey f) s.functions).isSome then
          .ok { s with functions := setK functionKey (functionKey f) (some f) s.functions }
        else .error "function does not exist"
      | .dropFunction sc n args _ =>
        if (lookup functionKey [sc, n, args] s.functions).isSome then
          .ok { s with functions := setK functionKey [sc, n, args] none s.functions }
        else .error "function does not exist"
      | .createView v =>
        if (lookup viewKey (viewKey v) s.views).isSome then .error "relation already exists"
        else .ok { s with views := setK viewKey (viewKey v) (some v) s.views }
      | .dropViews vs =>
        if s.views == vs then .ok { s with views := [] } else .error "views do not match"
      | .createTrigger t =>
        if (lookup triggerKey (triggerKey t) s.triggers).isSome then .error "trigger already exists"
        else .ok { s with triggers := setK triggerKey (triggerKey t) (some t) s.triggers }
      | .dropTrigger sc t n =>
        if (lookup triggerKey [sc, t, n] s.triggers).isSome then .ok { s with triggers := setK triggerKey [sc, t, n] none s.triggers }
        else .error "trigger does not exist"
      | .createTable t =>
        if (lookup tableKey (tableKey t) s.tables).isSome then .error "relation already exists"
        else .ok { s with tables := setK tableKey (tableKey t) (some t) s.tables }
      | .dropTable sc n =>
        if (lookup tableKey [sc, n] s.tables).isSome then .ok { s with tables := setK tableKey [sc, n] none s.tables }
        else .error "table does not exist"
      | .createIndex i _ =>
        if (lookup indexKey (indexKey i) s.indexes).isSome then .error "relation already exists"
        else .ok { s with indexes := setK indexKey (indexKey i) (some i) s.indexes }
      | .dropIndex sc n _ =>
        if (lookup indexKey [sc, n] s.indexes).isSome then .ok { s with indexes := setK indexKey [sc, n] none s.indexes }
        else .error "index does not exist"
      | .addColumn sc n _ => editTable s sc n (tableStep op)
      | .dropColumn sc n _ => editTable s sc n (tableStep op)
      | .alterColumnType sc n _ => editTable s sc n (tableStep op)
      | .setColumnDefault sc n _ _ => editTable s sc n (tableStep op)
      | .dropColumnDefault sc n _ => editTable s sc n (tableStep op)
      | .setColumnNotNull sc n _ _ => editTable s sc n (tableStep op)
      | .dropColumnNotNull sc n _ => editTable s sc n (tableStep op)
      | .setColumnExpression sc n _ _ => editTable s sc n (tableStep op)
      | .dropColumnExpression sc n _ => editTable s sc n (tableStep op)
      | .addConstraint sc n _ _ => editTable s sc n (tableStep op)
      | .validateConstraint sc n _ => editTable s sc n (tableStep op)
      | .dropConstraint sc n _ => editTable s sc n (tableStep op)

    def applyPlan (s : Schema) (ops : List MigrationOp) : Except String Schema := ops.foldlM applyOp s

    def isForeignKey : ConstraintKind → Bool
      | .foreignKey .. => true
      | _ => false

    def isCheck : ConstraintKind → Bool
      | .check _ => true
      | _ => false

    def isKey : ConstraintKind → Bool
      | .primaryKey _ => true
      | .unique _ => true
      | _ => false

    def sameConstraint (other : Option TableDef) (c : ConstraintDef) : Bool :=
      match other with
      | none => false
      | some t => lookup constraintKey [c.name] t.constraints == some c

    def hasColumn (t : TableDef) (c : ColumnDef) : Bool := (lookup columnKey [c.name] t.columns).isSome

    def enumKept (b : Schema) (e : EnumDef) : Bool :=
      match lookup enumKey (enumKey e) b.enums with
      | none => false
      | some be => e.values.isPrefixOf be.values

    /-- The enum at key `k` stays but loses or reorders labels, so it is created again. -/
    def recreatedEnum (a b : Schema) (k : List String) : Bool :=
      match lookup enumKey k a.enums with
      | some e => (lookup enumKey k b.enums).isSome && !enumKept b e
      | none => false

    /-- The column `c` of `a` changes its type as `bc` in `b`, or its enum is created again. -/
    def colRetyped (a b : Schema) (c bc : ColumnDef) : Bool :=
      bc.dataType != c.dataType || bc.typeRef != c.typeRef || recreatedEnum a b c.typeRef

    /-- Some column of the table at key `k` exists in `a` and `b` with a different type. -/
    def retypedTable (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables, lookup tableKey k b.tables with
      | some ta, some tb => ta.columns.any fun c =>
          match lookup columnKey [c.name] tb.columns with
          | some bc => colRetyped a b c bc
          | none => false
      | _, _ => false

    /-- Some column of the table at key `k` uses an enum that is created again. -/
    def swappedTable (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables with
      | some ta => ta.columns.any fun c => recreatedEnum a b c.typeRef
      | none => false

    /-- The table at key `k` is dropped, loses a column or changes a column type. -/
    def tableChanged (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables with
      | none => false
      | some ta =>
        match lookup tableKey k b.tables with
        | none => true
        | some tb => ta.columns.any (fun c => (lookup columnKey [c.name] tb.columns).isNone) || retypedTable a b k

    /-- A plain column of the table at key `k` becomes generated. -/
    def gainsGenerated (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables, lookup tableKey k b.tables with
      | some ta, some tb => ta.columns.any fun c =>
          match lookup columnKey [c.name] tb.columns with
          | some bc => c.generated.isNone && bc.generated.isSome
          | none => false
      | _, _ => false

    /-- The generated column `bc` of `b` replaces the column `c` of `a`: it is dropped and added again,
        because `c` is not generated, the table changes under it, or a plain column it may read is replaced. -/
    def colReplaced (a b : Schema) (k : List String) (c bc : ColumnDef) : Bool :=
      bc.generated.isSome && (c.generated.isNone || tableChanged a b k || gainsGenerated a b k)

    /-- The generated column `c` of `a` keeps its values as the plain column `bc` of `b`. -/
    def exprDropped (c bc : ColumnDef) : Bool := c.generated.isSome && bc.generated.isNone

    def stripExpr (c bc : ColumnDef) : ColumnDef := if exprDropped c bc then { c with generated := none } else c

    /-- The column `c` of a table of `a` after the drops, given the table `bt` of `b`. -/
    def midColumn (a b : Schema) (bt : TableDef) (c : ColumnDef) : Option ColumnDef :=
      match lookup columnKey [c.name] bt.columns with
      | some bc => if colReplaced a b (tableKey bt) c bc then none else some (stripExpr c bc)
      | none => none

    def keepsColumn (a b : Schema) (bt : TableDef) (c : ColumnDef) : Bool := (midColumn a b bt c).isSome

    def dropsExpression (bt : TableDef) (c : ColumnDef) : Bool :=
      match lookup columnKey [c.name] bt.columns with
      | some bc => exprDropped c bc
      | none => false

    /-- The column `bc` of `b` exists in the table `old` of `a` and is not replaced. -/
    def hadColumn (a b : Schema) (old : TableDef) (bc : ColumnDef) : Bool :=
      match lookup columnKey [bc.name] old.columns with
      | some c => !colReplaced a b (tableKey old) c bc
      | none => false

    /-- Some generated column of the table at key `k` is replaced. -/
    def replacedTable (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables, lookup tableKey k b.tables with
      | some ta, some tb => ta.columns.any fun c =>
          match lookup columnKey [c.name] tb.columns with
          | some bc => colReplaced a b k c bc
          | none => false
      | _, _ => false

    /-- Some column of the table at key `k` becomes generated, stops being generated or changes its expression. -/
    def generatedChanged (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables, lookup tableKey k b.tables with
      | some ta, some tb => ta.columns.any fun c =>
          match lookup columnKey [c.name] tb.columns with
          | some bc => bc.generated != c.generated
          | none => false
      | _, _ => false

    /-- A primary key, unique constraint or unique index of the table at key `k` is dropped or changed,
        or a column of the table changes to an enum that is created again, or a generated column is replaced. -/
    def keysChanged (a b : Schema) (k : List String) : Bool :=
      (match lookup tableKey k a.tables with
        | some ta => ta.constraints.any fun c => isKey c.kind && !sameConstraint (lookup tableKey k b.tables) c
        | none => false) ||
        a.indexes.any (fun i => i.unique && [i.schema, i.table] == k && lookup indexKey (indexKey i) b.indexes != some i) ||
        swappedTable a b k || replacedTable a b k

    /-- A constraint of the table at key `k` that is unchanged but still has to be dropped and added again:
        any constraint of a table whose generated column is replaced, a check on a table whose column types
        change, or a foreign key whose referenced key is dropped or rebuilt. -/
    def rebuildConstraint (a b : Schema) (k : List String) (c : ConstraintDef) : Bool :=
      replacedTable a b k ||
        match c.kind with
        | .check _ => retypedTable a b k
        | .foreignKey _ rs rt _ _ _ => keysChanged a b [rs, rt] || swappedTable a b k
        | _ => false

    def keptConstraint (a b : Schema) (other : Option TableDef) (c : ConstraintDef) : Bool :=
      match other with
      | none => false
      | some t => lookup constraintKey [c.name] t.constraints == some c && !rebuildConstraint a b (tableKey t) c

    /-- A unique index without a predicate or expression items, which a foreign key can reference.
        Expression items are rendered in parentheses. -/
    def foreignKeyTarget (i : IndexDef) : Bool :=
      i.unique && i.whereClause.isNone && i.items.all fun x => !x.startsWith "("

    /-- An unchanged index is kept unless it is on a table whose column types change. A possible foreign key
        target stays, because a kept foreign key may depend on it and PostgreSQL rebuilds it itself. -/
    def keptIndex (a b : Schema) (other : List IndexDef) (i : IndexDef) : Bool :=
      lookup indexKey (indexKey i) other == some i &&
        !(retypedTable a b [i.schema, i.table] && !foreignKeyTarget i || replacedTable a b [i.schema, i.table])

    /-- The table at key `k` changes or a generated column changes, so views and triggers on it are dropped
        first and created again. -/
    def tableTouched (a b : Schema) (k : List String) : Bool :=
      tableChanged a b k || generatedChanged a b k

    /-- The table at key `k` gains a column, so a view that selects `*` from it reads other columns. -/
    def tableWidened (a b : Schema) (k : List String) : Bool :=
      match lookup tableKey k a.tables, lookup tableKey k b.tables with
      | some ta, some tb => tb.columns.any fun c => (lookup columnKey [c.name] ta.columns).isNone
      | _, _ => false

    /-- A table is touched or an enum is not kept, so functions that read tables are dropped first. -/
    def lateDisturbed (a b : Schema) : Bool :=
      a.tables.any (fun t => tableTouched a b (tableKey t)) || a.enums.any (fun e => !enumKept b e)

    /-- The function `f` of `a` is removed in `b`, changes its signature, or reads tables that change, so it is dropped. -/
    def functionDropped (a b : Schema) (f : FunctionDef) : Bool :=
      match lookup functionKey (functionKey f) b.functions with
      | some g => g.signature != f.signature || (f.afterTables && lateDisturbed a b)
      | none => true

    def triggerFunctionDropped (a b : Schema) (t : TriggerDef) : Bool :=
      match lookup functionKey t.function a.functions with
      | some f => functionDropped a b f
      | none => false

    /-- An unchanged trigger is kept unless its table is touched or its function is dropped. -/
    def keptTrigger (a b : Schema) (other : List TriggerDef) (t : TriggerDef) : Bool :=
      lookup triggerKey (triggerKey t) other == some t &&
        !(tableTouched a b [t.schema, t.table] || triggerFunctionDropped a b t)

    /-- Something a view may depend on changes: a view changes or goes, a table is touched, an enum is
        created again or dropped, a sequence or a function is dropped. Then every view is dropped and created again. -/
    def viewsDisturbed (a b : Schema) : Bool :=
      a.views.any (fun v => lookup viewKey (viewKey v) b.views != some v) ||
        a.tables.any (fun t => tableTouched a b (tableKey t) || tableWidened a b (tableKey t)) ||
        a.enums.any (fun e => !enumKept b e) ||
        a.sequences.any (fun q => (lookup sequenceKey (sequenceKey q) b.sequences).isNone) ||
        a.functions.any (functionDropped a b)

    def keptView (a b : Schema) (other : List ViewDef) (v : ViewDef) : Bool :=
      lookup viewKey (viewKey v) other == some v && !viewsDisturbed a b

    def addConstraintOps (schema table : String) (c : ConstraintDef) (notValid : Bool) : List MigrationOp :=
      [.addConstraint schema table c notValid]

    def alterColumn (schema table : String) (old new : ColumnDef) (online : Bool) : List MigrationOp :=
      let retyped := old.dataType != new.dataType || old.typeRef != new.typeRef
      (if old.defaultExpr.isSome && (retyped || new.defaultExpr.isNone) then [.dropColumnDefault schema table new.name] else []) ++
      (if retyped then [.alterColumnType schema table new] else []) ++
      (match new.defaultExpr with
        | some d => if retyped || old.defaultExpr != some d then [.setColumnDefault schema table new.name d] else []
        | none => []) ++
      (match new.generated with
        | some e => if old.generated != some e then [.setColumnExpression schema table new.name e] else []
        | none => []) ++
      (if old.nullable && !new.nullable then [.setColumnNotNull schema table new.name online]
        else if !old.nullable && new.nullable then [.dropColumnNotNull schema table new.name] else [])

    def stripForeignKeys (t : TableDef) : TableDef :=
      { t with constraints := t.constraints.filter fun c => !isForeignKey c.kind }

    def dropForeignKeyOps (a b : Schema) : List MigrationOp :=
      a.tables.flatMap fun t =>
        (t.constraints.filter fun c => isForeignKey c.kind && !keptConstraint a b (lookup tableKey (tableKey t) b.tables) c).map
          fun c => .dropConstraint t.schema t.name c.name

    def dropTriggerOps (a b : Schema) : List MigrationOp :=
      (a.triggers.filter fun t => !keptTrigger a b b.triggers t).map fun t => .dropTrigger t.schema t.table t.name

    def dropViewOps (a b : Schema) : List MigrationOp :=
      if viewsDisturbed a b && !a.views.isEmpty then [.dropViews a.views] else []

    /-- Functions dropped before the tables change: those whose signature changes, and removed functions
        created after the tables. Other removed functions are dropped at the end. -/
    def dropFunctionOps (a b : Schema) : List MigrationOp :=
      (a.functions.filter fun f =>
          functionDropped a b f && ((lookup functionKey (functionKey f) b.functions).isSome || f.afterTables)).map
        fun f => .dropFunction f.schema f.name f.args false

    def dropIndexOps (a b : Schema) (online : Bool) : List MigrationOp :=
      (a.indexes.filter fun i => !keptIndex a b b.indexes i).map
        fun i => .dropIndex i.schema i.name online

    def dropTableOps (a b : Schema) : List MigrationOp :=
      a.tables.flatMap fun t =>
        match lookup tableKey (tableKey t) b.tables with
        | none => [.dropTable t.schema t.name]
        | some bt =>
          (t.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some bt) c).map
              (fun c => .dropConstraint t.schema t.name c.name) ++
            (t.columns.filter (dropsExpression bt)).map (fun c => .dropColumnExpression t.schema t.name c.name) ++
            (t.columns.filter fun c => c.generated.isSome && !keepsColumn a b bt c).map
              (fun c => .dropColumn t.schema t.name c.name) ++
            (t.columns.filter fun c => c.generated.isNone && !keepsColumn a b bt c).map
              fun c => .dropColumn t.schema t.name c.name

    /-- The columns of `a` that use the enum `e` and survive the drops: converted to `e` when they keep it in `b`,
        otherwise to `text` until the table changes. A default is restored only when `b` keeps it; any other
        default is set by the table changes. -/
    def enumColumns (a b : Schema) (e : EnumDef) : List EnumColumn :=
      a.tables.flatMap fun t =>
        match lookup tableKey (tableKey t) b.tables with
        | none => []
        | some bt => t.columns.filterMap fun c =>
          if c.typeRef == enumKey e then
            match lookup columnKey [c.name] bt.columns with
            | some bc =>
              if colReplaced a b (tableKey t) c bc then none
              else if bc.typeRef == c.typeRef then
                some ⟨t.schema, t.name, c.name, c.dataType, c.defaultExpr.isSome,
                  if bc.dataType == c.dataType && bc.defaultExpr == c.defaultExpr then c.defaultExpr else none⟩
              else some ⟨t.schema, t.name, c.name, "text", c.defaultExpr.isSome, none⟩
            | none => none
          else none

    def recreateEnumOps (a b : Schema) : List MigrationOp :=
      b.enums.flatMap fun e =>
        match lookup enumKey (enumKey e) a.enums with
        | some ae => if ae.values.isPrefixOf e.values then [] else [.recreateEnum e (enumColumns a b e)]
        | none => []

    def dropRemovedEnumOps (a b : Schema) : List MigrationOp :=
      (a.enums.filter fun e => (lookup enumKey (enumKey e) b.enums).isNone).map
        fun e => .dropEnum e.schema e.name

    def createSchemaOps (a b : Schema) : List MigrationOp :=
      (b.schemas.filter fun n => (lookup nameKey [n] a.schemas).isNone).map .createSchema

    def createEnumOps (a b : Schema) : List MigrationOp :=
      b.enums.flatMap fun e =>
        match lookup enumKey (enumKey e) a.enums with
        | some ae =>
          if ae.values.isPrefixOf e.values then (e.values.drop ae.values.length).map (.addEnumValue e.schema e.name)
          else []
        | none => [.createEnum e]

    def createSequenceOps (a b : Schema) : List MigrationOp :=
      b.sequences.flatMap fun q =>
        match lookup sequenceKey (sequenceKey q) a.sequences with
        | some p => if p == q then [] else [.alterSequence q]
        | none => [.createSequence q]

    def functionOps (a b : Schema) (f : FunctionDef) : List MigrationOp :=
      match lookup functionKey (functionKey f) a.functions with
      | some g => if functionDropped a b g then [.createFunction f] else if g == f then [] else [.replaceFunction f]
      | none => [.createFunction f]

    def createEarlyFunctionOps (a b : Schema) : List MigrationOp :=
      (b.functions.filter fun f => !f.afterTables).flatMap (functionOps a b)

    def createLateFunctionOps (a b : Schema) : List MigrationOp :=
      (b.functions.filter fun f => f.afterTables).flatMap (functionOps a b)

    def createViewOps (a b : Schema) : List MigrationOp :=
      (b.views.filter fun v => !keptView a b a.views v).map .createView

    def createTriggerOps (a b : Schema) : List MigrationOp :=
      (b.triggers.filter fun t => !keptTrigger a b a.triggers t).map .createTrigger

    def dropRemovedFunctionOps (a b : Schema) : List MigrationOp :=
      (a.functions.filter fun f => (lookup functionKey (functionKey f) b.functions).isNone && !f.afterTables).map
        fun f => .dropFunction f.schema f.name f.args true

    def dropSequenceOps (a b : Schema) : List MigrationOp :=
      (a.sequences.filter fun q => (lookup sequenceKey (sequenceKey q) b.sequences).isNone).map
        fun q => .dropSequence q.schema q.name

    def createTableOps (a b : Schema) (online : Bool) : List MigrationOp :=
      b.tables.flatMap fun t =>
        match lookup tableKey (tableKey t) a.tables with
        | none => [.createTable (stripForeignKeys t)]
        | some old =>
          (t.columns.filter fun c => c.generated.isNone && !hadColumn a b old c).map (.addColumn t.schema t.name) ++
            (t.columns.filter (hadColumn a b old)).flatMap (fun c =>
              match lookup columnKey [c.name] old.columns with
              | some oc => alterColumn t.schema t.name (stripExpr oc c) c online
              | none => []) ++
            (t.columns.filter fun c => c.generated.isSome && !hadColumn a b old c).map (.addColumn t.schema t.name) ++
            (t.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some old) c).flatMap
              fun c => addConstraintOps t.schema t.name c (online && isCheck c.kind)

    def addForeignKeyOps (a b : Schema) (online : Bool) : List MigrationOp :=
      b.tables.flatMap fun t =>
        (t.constraints.filter fun c => isForeignKey c.kind && !keptConstraint a b (lookup tableKey (tableKey t) a.tables) c).flatMap
          fun c => addConstraintOps t.schema t.name c online

    def createIndexOps (a b : Schema) (online : Bool) : List MigrationOp :=
      (b.indexes.filter fun i => !keptIndex a b a.indexes i).map fun i => .createIndex i online

    /-- Constraints added `NOT VALID` are validated after every constraint and index exists:
        checks added to existing tables and every foreign key. -/
    def validateOps (a b : Schema) (online : Bool) : List MigrationOp :=
      if online then
        b.tables.flatMap fun t =>
          (t.constraints.filter fun c =>
              (isForeignKey c.kind || (isCheck c.kind && (lookup tableKey (tableKey t) a.tables).isSome)) &&
                !keptConstraint a b (lookup tableKey (tableKey t) a.tables) c).map
            fun c => .validateConstraint t.schema t.name c.name
      else []

    def dropSchemaOps (a b : Schema) : List MigrationOp :=
      (a.schemas.filter fun n => (lookup nameKey [n] b.schemas).isNone).map .dropSchema

    def diffSchema (a b : Schema) (online : Bool) : List MigrationOp :=
      dropForeignKeyOps a b ++ dropTriggerOps a b ++ dropViewOps a b ++ dropFunctionOps a b ++ dropIndexOps a b online ++
        dropTableOps a b ++ recreateEnumOps a b ++ createSchemaOps a b ++ createEnumOps a b ++ createSequenceOps a b ++
        createEarlyFunctionOps a b ++ createTableOps a b online ++ createIndexOps a b online ++
        addForeignKeyOps a b online ++ validateOps a b online ++ createLateFunctionOps a b ++ createViewOps a b ++
        createTriggerOps a b ++ dropRemovedFunctionOps a b ++ dropSequenceOps a b ++ dropRemovedEnumOps a b ++
        dropSchemaOps a b

    inductive LockLevel where
      | accessShare
      | rowShare
      | rowExclusive
      | shareUpdateExclusive
      | share
      | shareRowExclusive
      | exclusive
      | accessExclusive
      deriving DecidableEq, Repr

    inductive HazardSeverity where
      | info
      | warning
      | danger
      deriving DecidableEq, Repr

    inductive HazardCode where
      | dropSchema
      | dropEnum
      | dropTable
      | dropColumn
      | dropConstraint
      | dropIndex
      | columnTypeRewrite
      | notNullWithoutDefault
      | notNullRequiresBackfill
      | constraintValidationLock
      | blockingIndexBuild
      | blockingIndexDrop
      | enumRecreationRequired
      | generatedColumnRewrite
      | generatedExpressionDropped
      | dropSequence
      | dropFunction
      | dropView
      | dropTrigger
      deriving DecidableEq, Repr

    structure Hazard where
      code : HazardCode
      severity : HazardSeverity
      object : String
      message : String
      deriving DecidableEq, Repr

    structure PlannedStep where
      op : MigrationOp
      lockLevel : LockLevel
      transactional : Bool
      hazards : List Hazard
      deriving DecidableEq, Repr

    def lockRank : LockLevel → Nat
      | .accessShare => 0
      | .rowShare => 1
      | .rowExclusive => 2
      | .shareUpdateExclusive => 3
      | .share => 4
      | .shareRowExclusive => 5
      | .exclusive => 6
      | .accessExclusive => 7

    def maxLock (a b : LockLevel) : LockLevel := if lockRank a < lockRank b then b else a

    def maxLockLevel (steps : List PlannedStep) : LockLevel :=
      steps.foldl (fun acc st => maxLock acc st.lockLevel) .accessShare

    def hazardSeverity : HazardCode → HazardSeverity
      | .dropSchema => .danger
      | .dropEnum => .danger
      | .dropTable => .danger
      | .dropColumn => .danger
      | .dropConstraint => .warning
      | .dropIndex => .warning
      | .columnTypeRewrite => .warning
      | .notNullWithoutDefault => .danger
      | .notNullRequiresBackfill => .warning
      | .constraintValidationLock => .warning
      | .blockingIndexBuild => .warning
      | .blockingIndexDrop => .warning
      | .enumRecreationRequired => .danger
      | .generatedColumnRewrite => .warning
      | .generatedExpressionDropped => .warning
      | .dropSequence => .danger
      | .dropFunction => .warning
      | .dropView => .warning
      | .dropTrigger => .warning

    def hazardMessage : HazardCode → String
      | .dropSchema => "Drops the schema."
      | .dropEnum => "Drops the enum type."
      | .dropTable => "Drops the table and all of its rows."
      | .dropColumn => "Drops the column and its data."
      | .dropConstraint => "Drops the constraint; the data is no longer checked by it."
      | .dropIndex => "Drops the index; queries that use it slow down."
      | .columnTypeRewrite => "Changing the column type rewrites the table under ACCESS EXCLUSIVE and fails when a value cannot be cast."
      | .notNullWithoutDefault => "Adding a NOT NULL column without a default fails on a table that has rows."
      | .notNullRequiresBackfill => "SET NOT NULL fails while the column holds NULL values; backfill them first."
      | .constraintValidationLock => "Validates every row while holding the lock; use --online to validate separately."
      | .blockingIndexBuild => "Builds the index while blocking writes; use --online for CREATE INDEX CONCURRENTLY."
      | .blockingIndexDrop => "Drops the index under ACCESS EXCLUSIVE; use --online for DROP INDEX CONCURRENTLY."
      | .enumRecreationRequired => "The enum lost or reordered labels, so it is renamed, created again and every column that uses it is cast through text; rows that hold a removed label make the cast fail."
      | .generatedColumnRewrite => "Computing a stored generated column rewrites the table under ACCESS EXCLUSIVE."
      | .generatedExpressionDropped => "The column keeps its values but is no longer computed."
      | .dropSequence => "Drops the sequence and its current value."
      | .dropFunction => "Drops the function; callers fail until it is created again."
      | .dropView => "Drops the views; queries that use them fail until they are created again."
      | .dropTrigger => "Drops the trigger; it does not fire until it is created again."

    def qualify (schema name : String) : String := schema ++ "." ++ name

    def opObject : MigrationOp → String
      | .createSchema n => n
      | .dropSchema n => n
      | .createEnum e => qualify e.schema e.name
      | .addEnumValue s n _ => qualify s n
      | .recreateEnum e _ => qualify e.schema e.name
      | .dropEnum s n => qualify s n
      | .createSequence q => qualify q.schema q.name
      | .alterSequence q => qualify q.schema q.name
      | .dropSequence s n => qualify s n
      | .createFunction f => qualify f.schema f.name ++ "(" ++ f.args ++ ")"
      | .replaceFunction f => qualify f.schema f.name ++ "(" ++ f.args ++ ")"
      | .dropFunction s n args _ => qualify s n ++ "(" ++ args ++ ")"
      | .createView v => qualify v.schema v.name
      | .dropViews vs => String.intercalate ", " (vs.map fun v => qualify v.schema v.name)
      | .createTrigger t => qualify (qualify t.schema t.table) t.name
      | .dropTrigger s t n => qualify (qualify s t) n
      | .createTable t => qualify t.schema t.name
      | .dropTable s n => qualify s n
      | .addColumn s t c => qualify (qualify s t) c.name
      | .dropColumn s t c => qualify (qualify s t) c
      | .alterColumnType s t c => qualify (qualify s t) c.name
      | .setColumnDefault s t c _ => qualify (qualify s t) c
      | .dropColumnDefault s t c => qualify (qualify s t) c
      | .setColumnNotNull s t c _ => qualify (qualify s t) c
      | .dropColumnNotNull s t c => qualify (qualify s t) c
      | .setColumnExpression s t c _ => qualify (qualify s t) c
      | .dropColumnExpression s t c => qualify (qualify s t) c
      | .addConstraint s t c _ => qualify (qualify s t) c.name
      | .validateConstraint s t c => qualify (qualify s t) c
      | .dropConstraint s t c => qualify (qualify s t) c
      | .createIndex i _ => qualify i.schema i.name
      | .dropIndex s n _ => qualify s n

    def opHazardCodes : MigrationOp → List HazardCode
      | .dropSchema _ => [.dropSchema]
      | .recreateEnum _ columns => if columns.isEmpty then [.enumRecreationRequired] else [.enumRecreationRequired, .columnTypeRewrite]
      | .dropEnum _ _ => [.dropEnum]
      | .dropSequence _ _ => [.dropSequence]
      | .dropFunction _ _ _ _ => [.dropFunction]
      | .dropViews _ => [.dropView]
      | .dropTrigger _ _ _ => [.dropTrigger]
      | .dropTable _ _ => [.dropTable]
      | .addColumn _ _ c =>
        if c.generated.isSome then [.generatedColumnRewrite]
        else if !c.nullable && c.defaultExpr.isNone then [.notNullWithoutDefault] else []
      | .setColumnExpression _ _ _ _ => [.generatedColumnRewrite]
      | .dropColumnExpression _ _ _ => [.generatedExpressionDropped]
      | .dropColumn _ _ _ => [.dropColumn]
      | .alterColumnType _ _ _ => [.columnTypeRewrite]
      | .setColumnNotNull _ _ _ online => if online then [.notNullRequiresBackfill] else [.notNullRequiresBackfill, .constraintValidationLock]
      | .addConstraint _ _ c notValid =>
        match c.kind with
        | .primaryKey _ => [.blockingIndexBuild]
        | .unique _ => [.blockingIndexBuild]
        | _ => if notValid then [] else [.constraintValidationLock]
      | .dropConstraint _ _ _ => [.dropConstraint]
      | .createIndex _ concurrently => if concurrently then [] else [.blockingIndexBuild]
      | .dropIndex _ _ concurrently => if concurrently then [.dropIndex] else [.dropIndex, .blockingIndexDrop]
      | _ => []

    def opLockLevel : MigrationOp → LockLevel
      | .createSchema _ => .accessShare
      | .createEnum _ => .accessShare
      | .createTable _ => .accessShare
      | .createSequence _ => .accessShare
      | .alterSequence _ => .shareRowExclusive
      | .createFunction _ => .accessShare
      | .replaceFunction _ => .accessShare
      | .createView _ => .accessShare
      | .createTrigger _ => .shareRowExclusive
      | .addEnumValue _ _ _ => .exclusive
      | .addConstraint _ _ c _ => if isForeignKey c.kind then .shareRowExclusive else .accessExclusive
      | .validateConstraint _ _ _ => .shareUpdateExclusive
      | .createIndex _ concurrently => if concurrently then .shareUpdateExclusive else .share
      | .dropIndex _ _ concurrently => if concurrently then .shareUpdateExclusive else .accessExclusive
      | _ => .accessExclusive

    def isConcurrentOp : MigrationOp → Bool
      | .createIndex _ concurrently => concurrently
      | .dropIndex _ _ concurrently => concurrently
      | _ => false

    def opTransactional : MigrationOp → Bool
      | .addEnumValue _ _ _ => false
      | .setColumnNotNull _ _ _ online => !online
      | .addConstraint _ _ _ notValid => !notValid
      | .validateConstraint _ _ _ => false
      | op => !isConcurrentOp op

    def isDestructiveOp : MigrationOp → Bool
      | .dropSchema _ => true
      | .recreateEnum _ _ => true
      | .dropEnum _ _ => true
      | .dropSequence _ _ => true
      | .dropFunction _ _ _ _ => true
      | .dropViews _ => true
      | .dropTrigger _ _ _ => true
      | .dropTable _ _ => true
      | .dropColumn _ _ _ => true
      | .dropColumnExpression _ _ _ => true
      | .dropConstraint _ _ _ => true
      | .dropIndex _ _ _ => true
      | _ => false

    def mkHazard (op : MigrationOp) (code : HazardCode) : Hazard :=
      ⟨code, hazardSeverity code, opObject op, hazardMessage code⟩

    def classifyOp (op : MigrationOp) : PlannedStep :=
      ⟨op, opLockLevel op, opTransactional op, (opHazardCodes op).map (mkHazard op)⟩

    def planMigration (a b : Schema) (online : Bool) : List PlannedStep :=
      (diffSchema a b online).map classifyOp

    def opPhase : MigrationOp → Nat
      | .dropConstraint _ _ _ => 0
      | .dropIndex _ _ _ => 0
      | .dropTable _ _ => 0
      | .dropColumn _ _ _ => 0
      | .dropColumnExpression _ _ _ => 0
      | .recreateEnum _ _ => 1
      | .createSchema _ => 2
      | .createEnum _ => 3
      | .addEnumValue _ _ _ => 3
      | .createIndex _ _ => 5
      | .addConstraint _ _ c _ => if isForeignKey c.kind then 6 else 4
      | .dropTrigger _ _ _ => 0
      | .dropViews _ => 0
      | .dropFunction _ _ _ late => if late then 9 else 0
      | .createSequence _ => 3
      | .alterSequence _ => 3
      | .createFunction f => if f.afterTables then 8 else 3
      | .replaceFunction f => if f.afterTables then 8 else 3
      | .validateConstraint _ _ _ => 7
      | .createView _ => 8
      | .createTrigger _ => 8
      | .dropSequence _ _ => 9
      | .dropEnum _ _ => 9
      | .dropSchema _ => 10
      | _ => 4

    theorem plan_lens {σ α β : Type} (run1 : σ → β → Except String σ) (key : α → List String)
        (get : σ → List α) (set : σ → List α → σ)
        (hgs : ∀ s l, get (set s l) = l) (hss : ∀ s l l', set (set s l) l' = set s l') (hsg : ∀ s, set s (get s) = s)
        (g : α → List β) (before after : α → Option α)
        (hafter : ∀ t x, after t = some x → key x = key t) :
        ∀ (ts : List α), Sorted key ts →
        (∀ t ∈ ts, ∀ s, Sorted key (get s) → lookup key (key t) (get s) = before t →
           (g t).foldlM run1 s = .ok (set s (setK key (key t) (after t) (get s)))) →
        ∀ s, Sorted key (get s) → (∀ t ∈ ts, lookup key (key t) (get s) = before t) →
        ∃ L, (ts.flatMap g).foldlM run1 s = .ok (set s L) ∧ Sorted key L ∧
          ∀ k, lookup key k L = match lookup key k ts with | some t => after t | none => lookup key k (get s) := by
      intro ts
      induction ts with
      | nil =>
        intro _ _ s hs _
        exact ⟨get s, by simp [hsg]; rfl, hs, by intro k; simp [lookup]⟩
      | cons t rest ih =>
        intro hts hg s hs hb
        have h1 := hg t (by simp) s hs (hb t (by simp))
        have hs1 : Sorted key (get (set s (setK key (key t) (after t) (get s)))) := by
          rw [hgs]; exact sorted_setK _ _ hs (fun x hx => hafter t x hx)
        have hb1 : ∀ t' ∈ rest, lookup key (key t') (get (set s (setK key (key t) (after t) (get s)))) = before t' := by
          intro t' ht'
          rw [hgs, lookup_setK _ _ _ _ (fun x hx => hafter t x hx)]
          have hne : key t' ≠ key t := Ne.symm (keyLt_ne (hts.head_lt ht'))
          simp [hne]
          exact hb t' (by simp [ht'])
        obtain ⟨L, hL, hLs, hLk⟩ := ih hts.tail (fun t' ht' => hg t' (by simp [ht'])) _ hs1 hb1
        refine ⟨L, ?_, hLs, ?_⟩
        · rw [List.flatMap_cons, List.foldlM_append, h1]
          simp only [bind, Except.bind]
          rw [hL, hss]
        · intro k
          rw [hLk k, hgs, lookup_setK _ _ _ _ (fun x hx => hafter t x hx)]
          by_cases e : key t = k
          · subst e
            have : lookup key (key t) rest = none :=
              lookup_eq_none (fun z hz => Ne.symm (keyLt_ne (hts.head_lt hz)))
            simp [this, lookup]
          · have e' : k ≠ key t := Ne.symm e
            simp only [lookup, e, e', ite_false]

    theorem lookup_filter {α : Type} {key : α → List String} (k : List String) (q : α → Bool) :
        ∀ {l : List α}, Sorted key l → lookup key k (l.filter q) = (lookup key k l).filter q
      | [], _ => rfl
      | y :: ys, hs => by
        have ih := lookup_filter k q hs.tail
        by_cases hq : q y = true
        · rw [List.filter_cons_of_pos hq]
          by_cases e : key y = k
          · simp [lookup, e, Option.filter, hq]
          · simp [lookup, e, ih]
        · rw [List.filter_cons_of_neg hq]
          by_cases e : key y = k
          · subst e
            have : lookup key (key y) ys = none := lookup_eq_none (fun z hz => Ne.symm (keyLt_ne (hs.head_lt hz)))
            rw [ih, this]; simp [lookup, Option.filter, hq]
          · simp [lookup, e, ih]

    theorem sorted_filter {α : Type} {key : α → List String} (q : α → Bool) {l : List α} (h : Sorted key l) :
        Sorted key (l.filter q) := List.Pairwise.filter _ h

    theorem applyPlan_nil (s : Schema) : applyPlan s [] = .ok s := rfl

    theorem applyPlan_append (s : Schema) (xs ys : List MigrationOp) :
        applyPlan s (xs ++ ys) = (applyPlan s xs).bind fun s' => applyPlan s' ys := by
      unfold applyPlan; rw [List.foldlM_append]; rfl

    theorem bind_ok {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x : Except String α).bind f = f x := rfl

    def opTable : MigrationOp → Option (String × String)
      | .addColumn sc n _ => some (sc, n)
      | .dropColumn sc n _ => some (sc, n)
      | .alterColumnType sc n _ => some (sc, n)
      | .setColumnDefault sc n _ _ => some (sc, n)
      | .dropColumnDefault sc n _ => some (sc, n)
      | .setColumnNotNull sc n _ _ => some (sc, n)
      | .dropColumnNotNull sc n _ => some (sc, n)
      | .setColumnExpression sc n _ _ => some (sc, n)
      | .dropColumnExpression sc n _ => some (sc, n)
      | .addConstraint sc n _ _ => some (sc, n)
      | .validateConstraint sc n _ => some (sc, n)
      | .dropConstraint sc n _ => some (sc, n)
      | _ => none

    theorem applyOp_nested {op : MigrationOp} {sc n : String} (h : opTable op = some (sc, n)) (s : Schema) :
        applyOp s op = editTable s sc n (tableStep op) := by
      cases op <;> simp_all [opTable, applyOp]

    theorem editColumn_key {t t' : TableDef} {n : String} {f : ColumnDef → ColumnDef} (h : editColumn t n f = .ok t') :
        tableKey t' = tableKey t := by
      unfold editColumn at h; split at h <;> cases h; rfl

    theorem tableStep_key {op : MigrationOp} {t t' : TableDef} (h : tableStep op t = .ok t') : tableKey t' = tableKey t := by
      cases op <;> simp only [tableStep] at h <;> (try split at h) <;> (try cases h) <;> (try rfl) <;> exact editColumn_key h

    def tableRun (t : TableDef) (ops : List MigrationOp) : Except String TableDef := ops.foldlM (fun t op => tableStep op t) t

    theorem tableRun_key : ∀ {ops : List MigrationOp} {t t' : TableDef}, tableRun t ops = .ok t' → tableKey t' = tableKey t
      | [], t, t', h => by cases h; rfl
      | op :: rest, t, t', h => by
        unfold tableRun at h
        simp only [List.foldlM_cons] at h
        cases h1 : tableStep op t with
        | error e => rw [h1] at h; cases h
        | ok t1 =>
          rw [h1] at h
          exact (tableRun_key (t := t1) h).trans (tableStep_key h1)

    theorem plan_nested (sc n : String) : ∀ (ops : List MigrationOp), (∀ op ∈ ops, opTable op = some (sc, n)) →
        ∀ (s : Schema) (t t' : TableDef), Sorted tableKey s.tables → lookup tableKey [sc, n] s.tables = some t →
        tableRun t ops = .ok t' → applyPlan s ops = .ok { s with tables := setK tableKey [sc, n] (some t') s.tables }
      | [], _, s, t, t', hs, hl, hr => by
        cases hr
        rw [setK_lookup_self hs hl]; rfl
      | op :: rest, hops, s, t, t', hs, hl, hr => by
        have hkt : tableKey t = [sc, n] := lookup_key hl
        unfold tableRun at hr
        simp only [List.foldlM_cons] at hr
        cases h1 : tableStep op t with
        | error e => rw [h1] at hr; cases hr
        | ok t1 =>
          rw [h1] at hr
          have hk1 : tableKey t1 = [sc, n] := (tableStep_key h1).trans hkt
          have hk' : tableKey t' = [sc, n] := (tableRun_key (t := t1) hr).trans hk1
          have hv1 : ∀ x, some t1 = some x → tableKey x = [sc, n] := by intro x e; cases e; exact hk1
          have hv' : ∀ x, some t' = some x → tableKey x = [sc, n] := by intro x e; cases e; exact hk'
          have hstep : applyOp s op = .ok { s with tables := setK tableKey [sc, n] (some t1) s.tables } := by
            simp only [applyOp_nested (hops op (by simp)), editTable, hl, h1]; rfl
          have ih := plan_nested sc n rest (fun o ho => hops o (by simp [ho])) { s with tables := setK tableKey [sc, n] (some t1) s.tables } t1 t'
            (sorted_setK _ _ hs hv1) (by rw [lookup_setK _ _ _ _ hv1]; simp) hr
          show List.foldlM applyOp s (op :: rest) = _
          rw [List.foldlM_cons, hstep]
          show applyPlan _ rest = _
          rw [ih, setK_setK hs hv1 hv']

    theorem map_as_flatMap {α β : Type} (f : α → β) (l : List α) : l.map f = l.flatMap fun x => [f x] := by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]

    structure WF (s : Schema) : Prop where
      schemas : Sorted nameKey s.schemas
      enums : Sorted enumKey s.enums
      values : ∀ e ∈ s.enums, nodupB e.values = true
      tables : Sorted tableKey s.tables
      columns : ∀ t ∈ s.tables, Sorted columnKey t.columns
      constraints : ∀ t ∈ s.tables, Sorted constraintKey t.constraints
      indexes : Sorted indexKey s.indexes
      sequences : Sorted sequenceKey s.sequences
      functions : Sorted functionKey s.functions
      views : Sorted viewKey s.views
      triggers : Sorted triggerKey s.triggers

    theorem wf_of_wellFormed {s : Schema} (h : WellFormed s) : WF s := by
      unfold WellFormed wellFormed at h
      simp only [Bool.and_eq_true, List.all_eq_true, tableWellFormed] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
      exact ⟨sortedK_iff.mp h1, sortedK_iff.mp h2, h3, sortedK_iff.mp h4,
        fun t ht => sortedK_iff.mp (h5 t ht).1, fun t ht => sortedK_iff.mp (h5 t ht).2, sortedK_iff.mp h6,
        sortedK_iff.mp h7, sortedK_iff.mp h8, sortedK_iff.mp h9, sortedK_iff.mp h10⟩

    theorem filter_ext_lookup {α : Type} {key : α → List String} {l L : List α} (p : α → Bool) (hl : Sorted key l) (hL : Sorted key L)
        (h : ∀ k, lookup key k L = match lookup key k (l.filter p) with | some _ => none | none => lookup key k l) :
        L = l.filter fun x => !p x := by
      apply sorted_ext hL (sorted_filter _ hl)
      intro k
      rw [h k, lookup_filter _ _ hl, lookup_filter _ _ hl]
      cases e : lookup key k l with
      | none => rfl
      | some x => cases hp : p x <;> simp [Option.filter, hp]

    theorem run_drop_constraints (sc n : String) (p : ConstraintDef → Bool) (t : TableDef) (cs : List ConstraintDef) (hcs : t.constraints = cs)
        (hs : Sorted constraintKey cs) :
        tableRun t ((cs.filter p).map fun c => .dropConstraint sc n c.name) =
          .ok { t with constraints := cs.filter fun c => !p c } := by
      subst hcs
      rw [map_as_flatMap]
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens (fun t op => tableStep op t) constraintKey TableDef.constraints
        (fun t l => { t with constraints := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => [MigrationOp.dropConstraint sc n c.name]) some (fun _ => none) (by intro _ _ e; cases e)
        (t.constraints.filter p) (sorted_filter _ hs)
        (by
          intro c _ s _ hl
          simp only [List.foldlM_cons, List.foldlM_nil]
          have : (lookup constraintKey [c.name] s.constraints).isSome = true := by
            show (lookup constraintKey (constraintKey c) s.constraints).isSome = true
            rw [hl]; rfl
          simp [tableStep, this]; rfl)
        t hs (by
          intro c hc
          exact lookup_sorted_mem hs (List.mem_filter.mp hc).1)
      unfold tableRun
      rw [hL, filter_ext_lookup p hs hLs hLk]

    theorem run_drop_columns (sc n : String) (p : ColumnDef → Bool) (t : TableDef) (cs : List ColumnDef) (hcs : t.columns = cs)
        (hs : Sorted columnKey cs) :
        tableRun t ((cs.filter p).map fun c => .dropColumn sc n c.name) =
          .ok { t with columns := cs.filter fun c => !p c } := by
      subst hcs
      rw [map_as_flatMap]
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens (fun t op => tableStep op t) columnKey TableDef.columns
        (fun t l => { t with columns := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => [MigrationOp.dropColumn sc n c.name]) some (fun _ => none) (by intro _ _ e; cases e)
        (t.columns.filter p) (sorted_filter _ hs)
        (by
          intro c _ s _ hl
          simp only [List.foldlM_cons, List.foldlM_nil]
          have : (lookup columnKey [c.name] s.columns).isSome = true := by
            show (lookup columnKey (columnKey c) s.columns).isSome = true
            rw [hl]; rfl
          simp [tableStep, this]; rfl)
        t hs (by
          intro c hc
          exact lookup_sorted_mem hs (List.mem_filter.mp hc).1)
      unfold tableRun
      rw [hL, filter_ext_lookup p hs hLs hLk]

    def p0Table (a b : Schema) (t : TableDef) : TableDef :=
      { t with constraints := t.constraints.filter fun c =>
          !(isForeignKey c.kind && !keptConstraint a b (lookup tableKey (tableKey t) b.tables) c) }

    theorem lookup_match_some {α : Type} {key : α → List String} (k : List String) (l : List α) (f : α → α) :
        (match lookup key k l with | some t => some (f t) | none => lookup key k l) = (lookup key k l).map f := by
      cases lookup key k l <;> rfl

    theorem phase0 (a b : Schema) (ha : WF a) :
        ∃ L, applyPlan a (dropForeignKeyOps a b) = .ok { a with tables := L } ∧ Sorted tableKey L ∧
          ∀ k, lookup tableKey k L = (lookup tableKey k a.tables).map (p0Table a b) := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp tableKey Schema.tables (fun s l => { s with tables := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun t => (t.constraints.filter fun c =>
          isForeignKey c.kind && !keptConstraint a b (lookup tableKey (tableKey t) b.tables) c).map
            fun c => MigrationOp.dropConstraint t.schema t.name c.name)
        some (fun t => some (p0Table a b t)) (by intro t x e; cases e; rfl)
        a.tables ha.tables
        (by
          intro t ht s hs hl
          exact plan_nested t.schema t.name _ (by
              intro op hop
              simp only [List.mem_map] at hop
              obtain ⟨c, _, rfl⟩ := hop; rfl)
            s t _ hs hl (run_drop_constraints _ _ _ t _ rfl (ha.constraints t ht)))
        a ha.tables (fun t ht => lookup_sorted_mem ha.tables ht)
      exact ⟨L, hL, hLs, fun k => (hLk k).trans (lookup_match_some k a.tables _)⟩

    theorem drop_lookup {α : Type} {key : α → List String} (p : α → Bool) {l : List α} (hl : Sorted key l) (k : List String) :
        (match lookup key k (l.filter p) with | some _ => none | none => lookup key k l) = (lookup key k l).filter fun x => !p x := by
      rw [lookup_filter _ _ hl]
      cases lookup key k l with
      | none => rfl
      | some x => cases hp : p x <;> simp [Option.filter, hp]

    theorem phase1 (a b : Schema) (ha : WF a) (online : Bool) (s : Schema) (hs : s.indexes = a.indexes) :
        ∃ L, applyPlan s (dropIndexOps a b online) = .ok { s with indexes := L } ∧ Sorted indexKey L ∧
          ∀ k, lookup indexKey k L = (lookup indexKey k a.indexes).filter (keptIndex a b b.indexes) := by
      have hsi : Sorted indexKey s.indexes := hs ▸ ha.indexes
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp indexKey Schema.indexes (fun s l => { s with indexes := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun i => [MigrationOp.dropIndex i.schema i.name online]) some (fun _ => none) (by intro _ _ e; cases e)
        (a.indexes.filter fun i => !keptIndex a b b.indexes i) (sorted_filter _ ha.indexes)
        (by
          intro i _ s' _ hl
          have : (lookup indexKey [i.schema, i.name] s'.indexes).isSome = true := by
            show (lookup indexKey (indexKey i) s'.indexes).isSome = true
            rw [hl]; rfl
          simp only [List.foldlM_cons, List.foldlM_nil, applyOp, this]; rfl)
        s hsi (by
          intro i hi
          rw [hs]; exact lookup_sorted_mem ha.indexes (List.mem_filter.mp hi).1)
      refine ⟨L, by unfold dropIndexOps; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k, hs, drop_lookup _ ha.indexes k]
      simp

    def midTable (a b : Schema) (t bt : TableDef) : TableDef :=
      { t with columns := t.columns.filterMap (midColumn a b bt), constraints := t.constraints.filter (keptConstraint a b (some bt)) }

    theorem tableRun_append (t : TableDef) (xs ys : List MigrationOp) :
        tableRun t (xs ++ ys) = (tableRun t xs).bind fun t' => tableRun t' ys := by
      unfold tableRun; rw [List.foldlM_append]; rfl

    theorem lookup_filterMap {α : Type} {key : α → List String} (f : α → Option α) (hf : ∀ x y, f x = some y → key y = key x)
        (k : List String) : ∀ {l : List α}, Sorted key l → lookup key k (l.filterMap f) = (lookup key k l).bind f
      | [], _ => rfl
      | y :: ys, hs => by
        have ih := lookup_filterMap f hf k hs.tail
        by_cases e : key y = k
        · subst e
          have hn : lookup key (key y) ys = none := lookup_eq_none (fun z hz => Ne.symm (keyLt_ne (hs.head_lt hz)))
          cases hy : f y with
          | none => simp [hy, ih, hn, lookup]
          | some z => simp [hy, lookup, hf y z hy]
        · cases hy : f y with
          | none => simp [hy, ih, lookup, e]
          | some z =>
            have hz : key z ≠ k := by rw [hf y z hy]; exact e
            simp [hy, lookup, e, hz, ih]

    theorem sorted_filterMap {α : Type} {key : α → List String} (f : α → Option α) (hf : ∀ x y, f x = some y → key y = key x)
        {l : List α} (hs : Sorted key l) : Sorted key (l.filterMap f) := by
      induction l with
      | nil => exact List.Pairwise.nil
      | cons y ys ih =>
        cases hy : f y with
        | none => simp only [List.filterMap_cons, hy]; exact ih hs.tail
        | some z =>
          simp only [List.filterMap_cons, hy]
          refine List.Pairwise.cons ?_ (ih hs.tail)
          intro w hw
          obtain ⟨x, hx, hxw⟩ := List.mem_filterMap.mp hw
          rw [hf y z hy, hf x w hxw]
          exact hs.head_lt hx

    theorem run_cols_add (sc n : String) (l : List ColumnDef) (hl : Sorted columnKey l) (t : TableDef)
        (hs : Sorted columnKey t.columns) (hin : ∀ x ∈ l, lookup columnKey (columnKey x) t.columns = none) :
        ∃ L, tableRun t (l.map (.addColumn sc n)) = .ok { t with columns := L } ∧ Sorted columnKey L ∧
          ∀ k, lookup columnKey k L = match lookup columnKey k l with | some c => some c | none => lookup columnKey k t.columns := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens (fun t op => tableStep op t) columnKey TableDef.columns
        (fun t l => { t with columns := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => [MigrationOp.addColumn sc n c]) (fun _ => none) some (by intro _ _ e; cases e; rfl) l hl
        (by
          intro c _ s _ h
          have : (lookup columnKey [c.name] s.columns).isSome = false := by
            show (lookup columnKey (columnKey c) s.columns).isSome = false
            rw [h]; rfl
          simp only [List.foldlM_cons, List.foldlM_nil, tableStep, this]; rfl)
        t hs hin
      refine ⟨L, by unfold tableRun; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k]; cases lookup columnKey k l <;> rfl

    theorem run_cols_drop (sc n : String) (l : List ColumnDef) (hl : Sorted columnKey l) (t : TableDef)
        (hs : Sorted columnKey t.columns) (hin : ∀ x ∈ l, (lookup columnKey (columnKey x) t.columns).isSome = true) :
        ∃ L, tableRun t (l.map fun c => .dropColumn sc n c.name) = .ok { t with columns := L } ∧ Sorted columnKey L ∧
          ∀ k, lookup columnKey k L = match lookup columnKey k l with | some _ => none | none => lookup columnKey k t.columns := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens (fun t op => tableStep op t) columnKey TableDef.columns
        (fun t l => { t with columns := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => [MigrationOp.dropColumn sc n c.name]) (fun c => lookup columnKey (columnKey c) t.columns) (fun _ => none)
        (by intro _ _ e; cases e) l hl
        (by
          intro c hc s _ h
          have : (lookup columnKey [c.name] s.columns).isSome = true := by
            show (lookup columnKey (columnKey c) s.columns).isSome = true
            rw [h]; exact hin c hc
          simp only [List.foldlM_cons, List.foldlM_nil, tableStep, this]; rfl)
        t hs (fun _ _ => rfl)
      refine ⟨L, by unfold tableRun; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k]; cases lookup columnKey k l <;> rfl

    theorem run_cols_strip (sc n : String) (l : List ColumnDef) (hl : Sorted columnKey l) (t : TableDef)
        (hs : Sorted columnKey t.columns) (hin : ∀ x ∈ l, lookup columnKey (columnKey x) t.columns = some x) :
        ∃ L, tableRun t (l.map fun c => .dropColumnExpression sc n c.name) = .ok { t with columns := L } ∧
          Sorted columnKey L ∧
          ∀ k, lookup columnKey k L = match lookup columnKey k l with
            | some c => some { c with generated := none }
            | none => lookup columnKey k t.columns := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens (fun t op => tableStep op t) columnKey TableDef.columns
        (fun t l => { t with columns := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => [MigrationOp.dropColumnExpression sc n c.name]) some (fun c => some { c with generated := none })
        (by intro _ _ e; cases e; rfl) l hl
        (by
          intro c _ s _ h
          have h' : lookup columnKey [c.name] s.columns = some c := h
          simp only [List.foldlM_cons, List.foldlM_nil, tableStep, editColumn, h']; rfl)
        t hs hin
      refine ⟨L, by unfold tableRun; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k]; cases lookup columnKey k l <;> rfl

    theorem midColumn_key (a b : Schema) (bt : TableDef) (c y : ColumnDef) (h : midColumn a b bt c = some y) :
        columnKey y = columnKey c := by
      unfold midColumn at h
      split at h
      · split at h
        · cases h
        · cases h; unfold stripExpr; split <;> rfl
      · cases h

    theorem colReplaced_generated {a b : Schema} {k : List String} {c bc : ColumnDef} (h : colReplaced a b k c bc = true) :
        bc.generated.isSome = true := by
      simp only [colReplaced, Bool.and_eq_true] at h; exact h.1

    /-- The columns of the table `t` of `a` after the drops of `dropTableOps`, given the table `bt` of `b`. -/
    theorem run_mid_columns (a b : Schema) (sc n : String) (t bt : TableDef)
        (hs : Sorted columnKey t.columns) (u : TableDef) (hu : u.columns = t.columns) :
        tableRun u ((t.columns.filter (dropsExpression bt)).map (fun c => .dropColumnExpression sc n c.name) ++
            (t.columns.filter fun c => c.generated.isSome && !keepsColumn a b bt c).map (fun c => .dropColumn sc n c.name) ++
            (t.columns.filter fun c => c.generated.isNone && !keepsColumn a b bt c).map fun c => .dropColumn sc n c.name) =
          .ok { u with columns := t.columns.filterMap (midColumn a b bt) } := by
      have hus : Sorted columnKey u.columns := hu ▸ hs
      obtain ⟨C1, h1, h1s, h1k⟩ := run_cols_strip sc n (t.columns.filter (dropsExpression bt)) (sorted_filter _ hs) u hus (by
        intro x hx; rw [hu]; exact lookup_sorted_mem hs (List.mem_filter.mp hx).1)
      have hsome : ∀ x ∈ t.columns, (lookup columnKey (columnKey x) C1).isSome = true := by
        intro x hx
        rw [h1k]
        cases lookup columnKey (columnKey x) (t.columns.filter (dropsExpression bt)) with
        | some _ => rfl
        | none => rw [hu, lookup_sorted_mem hs hx]; rfl
      obtain ⟨C2, h2, h2s, h2k⟩ := run_cols_drop sc n (t.columns.filter fun c => c.generated.isSome && !keepsColumn a b bt c)
        (sorted_filter _ hs) { u with columns := C1 } h1s (by
        intro x hx; exact hsome x (List.mem_filter.mp hx).1)
      obtain ⟨C3, h3, h3s, h3k⟩ := run_cols_drop sc n (t.columns.filter fun c => c.generated.isNone && !keepsColumn a b bt c)
        (sorted_filter _ hs) { { u with columns := C1 } with columns := C2 } h2s (by
        intro x hx
        show (lookup columnKey (columnKey x) C2).isSome = true
        rw [h2k, lookup_filter _ _ hs, lookup_sorted_mem hs (List.mem_filter.mp hx).1]
        have hg : x.generated.isNone = true := by have := (List.mem_filter.mp hx).2; simp_all
        have : (x.generated.isSome && !keepsColumn a b bt x) = false := by
          cases e : x.generated <;> simp_all
        simp only [Option.filter, this, Bool.false_eq_true, ite_false]
        exact hsome x (List.mem_filter.mp hx).1)
      have hfin : C3 = t.columns.filterMap (midColumn a b bt) := by
        apply sorted_ext h3s (sorted_filterMap _ (midColumn_key a b bt) hs)
        intro k
        rw [h3k, h2k, h1k, lookup_filter _ _ hs, lookup_filter _ _ hs, lookup_filter _ _ hs, hu,
          lookup_filterMap _ (midColumn_key a b bt) _ hs]
        cases hk : lookup columnKey k t.columns with
        | none => rfl
        | some c =>
          simp only [Option.filter, Option.bind]
          cases hb : lookup columnKey [c.name] bt.columns with
          | none =>
            have e1 : midColumn a b bt c = none := by simp [midColumn, hb]
            have e2 : keepsColumn a b bt c = false := by simp [keepsColumn, e1]
            have e3 : dropsExpression bt c = false := by simp [dropsExpression, hb]
            simp only [e1, e2, e3]
            cases c.generated <;> simp
          | some bc =>
            cases hr : colReplaced a b (tableKey bt) c bc with
            | true =>
              have hbg := colReplaced_generated hr
              have e1 : midColumn a b bt c = none := by simp [midColumn, hb, hr]
              have e2 : keepsColumn a b bt c = false := by simp [keepsColumn, e1]
              have e3 : dropsExpression bt c = false := by
                simp only [dropsExpression, hb, exprDropped]
                cases e : bc.generated <;> simp_all
              simp only [e1, e2, e3]
              cases c.generated <;> simp
            | false =>
              have e1 : midColumn a b bt c = some (stripExpr c bc) := by simp [midColumn, hb, hr]
              have e2 : keepsColumn a b bt c = true := by simp [keepsColumn, e1]
              have e3 : dropsExpression bt c = exprDropped c bc := by simp [dropsExpression, hb]
              simp only [e1, e2, e3]
              unfold stripExpr
              cases exprDropped c bc <;> cases c.generated <;> simp
      rw [tableRun_append, tableRun_append]
      unfold tableRun at *
      rw [h1, bind_ok, h2, bind_ok, h3, hfin]

    theorem phase2 (a b : Schema) (ha : WF a) (s : Schema) (hs : Sorted tableKey s.tables)
        (hl : ∀ k, lookup tableKey k s.tables = (lookup tableKey k a.tables).map (p0Table a b)) :
        ∃ L, applyPlan s (dropTableOps a b) = .ok { s with tables := L } ∧ Sorted tableKey L ∧
          ∀ k, lookup tableKey k L = (lookup tableKey k a.tables).bind fun t => (lookup tableKey k b.tables).map (midTable a b t) := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp tableKey Schema.tables (fun s l => { s with tables := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun t => match lookup tableKey (tableKey t) b.tables with
          | none => [MigrationOp.dropTable t.schema t.name]
          | some bt =>
            (t.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some bt) c).map
                (fun c => MigrationOp.dropConstraint t.schema t.name c.name) ++
              (t.columns.filter (dropsExpression bt)).map (fun c => MigrationOp.dropColumnExpression t.schema t.name c.name) ++
              (t.columns.filter fun c => c.generated.isSome && !keepsColumn a b bt c).map
                (fun c => MigrationOp.dropColumn t.schema t.name c.name) ++
              (t.columns.filter fun c => c.generated.isNone && !keepsColumn a b bt c).map
                fun c => MigrationOp.dropColumn t.schema t.name c.name)
        (fun t => some (p0Table a b t)) (fun t => (lookup tableKey (tableKey t) b.tables).map (midTable a b t))
        (by intro t x e; simp only [Option.map_eq_some_iff] at e; obtain ⟨_, _, rfl⟩ := e; rfl)
        a.tables ha.tables
        (by
          intro t ht s' hs' hl'
          cases hb : lookup tableKey (tableKey t) b.tables with
          | none =>
            have : (lookup tableKey [t.schema, t.name] s'.tables).isSome = true := by
              show (lookup tableKey (tableKey t) s'.tables).isSome = true
              rw [hl']; rfl
            simp only [List.foldlM_cons, List.foldlM_nil, applyOp, this]; rfl
          | some bt =>
            simp only []
            apply plan_nested t.schema t.name _ (by
                intro op hop
                simp only [List.mem_append, List.mem_map] at hop
                rcases hop with ((⟨c, _, rfl⟩ | ⟨c, _, rfl⟩) | ⟨c, _, rfl⟩) | ⟨c, _, rfl⟩ <;> rfl)
              s' (p0Table a b t) _ hs' hl'
            rw [show ∀ (A B C D : List MigrationOp), A ++ B ++ C ++ D = A ++ (B ++ C ++ D) from
              fun A B C D => by simp only [List.append_assoc], tableRun_append]
            have hc : (t.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some bt) c) =
                (p0Table a b t).constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some bt) c := by
              simp only [p0Table, List.filter_filter]
              apply List.filter_congr
              intro c _
              cases isForeignKey c.kind <;> simp
            rw [hc, run_drop_constraints _ _ _ _ _ rfl (sorted_filter _ (ha.constraints t ht))]
            rw [bind_ok]
            refine (run_mid_columns a b t.schema t.name t bt (ha.columns t ht) _ ?_).trans ?_
            · rfl
            simp only [midTable, p0Table, List.filter_filter, hb]
            congr 2
            apply List.filter_congr
            intro c _
            cases isForeignKey c.kind <;> cases keptConstraint a b (some bt) c <;> simp)
        s hs (fun t ht => by rw [hl, lookup_sorted_mem ha.tables ht]; rfl)
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k, hl k]
      cases e : lookup tableKey k a.tables with
      | none => rfl
      | some t =>
        have := lookup_key e
        subst this
        rfl

    theorem phase3 (a : Schema) (ha : WF a) (p : EnumDef → Bool) (s : Schema) (hse : Sorted enumKey s.enums)
        (hs : ∀ e ∈ a.enums, p e = true → lookup enumKey (enumKey e) s.enums = some e) :
        ∃ L, applyPlan s ((a.enums.filter p).map fun e => .dropEnum e.schema e.name) = .ok { s with enums := L } ∧
          Sorted enumKey L ∧
          ∀ k, lookup enumKey k L = match lookup enumKey k (a.enums.filter p) with
            | some _ => none
            | none => lookup enumKey k s.enums := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp enumKey Schema.enums (fun s l => { s with enums := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun e => [MigrationOp.dropEnum e.schema e.name]) some (fun _ => none)
        (by intro _ _ e; cases e)
        (a.enums.filter p) (sorted_filter _ ha.enums)
        (by
          intro e _ s' _ hl
          have : (lookup enumKey [e.schema, e.name] s'.enums).isSome = true := by
            show (lookup enumKey (enumKey e) s'.enums).isSome = true
            rw [hl]; rfl
          simp only [List.foldlM_cons, List.foldlM_nil, applyOp, this]; rfl)
        s hse (by
          intro e he
          exact hs e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2)
      refine ⟨L, by rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k]
      cases lookup enumKey k (a.enums.filter p) <;> rfl

    theorem setK_none_absent {α : Type} {key : α → List String} {k : List String} {l : List α}
        (h : lookup key k l = none) : setK key k none l = l := by
      simp only [setK, eraseK]
      apply List.filter_eq_self.mpr
      intro y hy
      have := (lookup_none_iff.mp h) y hy
      simp [this]

    theorem setK_self {α : Type} {key : α → List String} {k : List String} {l : List α} (hs : Sorted key l) :
        setK key k (lookup key k l) l = l := by
      cases h : lookup key k l with
      | none => exact setK_none_absent h
      | some x => exact setK_lookup_self hs h

    /-- The enum of `a` that is left before `createEnumOps`: an appended enum keeps its old labels,
        a recreated one already has the labels of `b`. -/
    def enumMid (a : Schema) (e : EnumDef) : Option EnumDef :=
      match lookup enumKey (enumKey e) a.enums with
      | some ae => if ae.values.isPrefixOf e.values then some ae else some e
      | none => none

    theorem enumMid_key (a : Schema) (e x : EnumDef) (h : enumMid a e = some x) : enumKey x = enumKey e := by
      unfold enumMid at h
      split at h
      · rename_i ae hae
        split at h
        · cases h; exact lookup_key hae
        · cases h; rfl
      · cases h

    theorem phase_recreate (a b : Schema) (ha : WF a) (hb : WF b) (s : Schema) (hs : s.enums = a.enums) :
        ∃ L, applyPlan s (recreateEnumOps a b) = .ok { s with enums := L } ∧ Sorted enumKey L ∧
          ∀ k, lookup enumKey k L = match lookup enumKey k b.enums with
            | some e => enumMid a e
            | none => lookup enumKey k a.enums := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp enumKey Schema.enums (fun s l => { s with enums := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun e => match lookup enumKey (enumKey e) a.enums with
          | some ae => if ae.values.isPrefixOf e.values then [] else [.recreateEnum e (enumColumns a b e)]
          | none => [])
        (fun e => lookup enumKey (enumKey e) a.enums) (enumMid a) (enumMid_key a)
        b.enums hb.enums
        (by
          intro e _ s' hs' hl'
          unfold enumMid
          cases hae : lookup enumKey (enumKey e) a.enums with
          | none =>
            rw [hae] at hl'
            simp only [List.foldlM_nil]
            rw [setK_none_absent hl']; rfl
          | some ae =>
            rw [hae] at hl'
            by_cases hp : ae.values.isPrefixOf e.values = true
            · simp only [hp, ite_true, List.foldlM_nil]
              rw [setK_lookup_self hs' hl']; rfl
            · simp only [hp, Bool.false_eq_true, ite_false, List.foldlM_cons, List.foldlM_nil, applyOp, hl']; rfl)
        s (hs ▸ ha.enums) (by intro e _; rw [hs])
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k, hs]
      cases lookup enumKey k b.enums <;> rfl

    theorem phase4 (a b : Schema) (ha : WF a) (hb : WF b) (s : Schema) (hs : s.schemas = a.schemas) :
        ∃ L, applyPlan s (createSchemaOps a b) = .ok { s with schemas := L } ∧ Sorted nameKey L ∧
          ∀ k, lookup nameKey k L = match lookup nameKey k (b.schemas.filter fun n => (lookup nameKey [n] a.schemas).isNone) with
            | some n => some n
            | none => lookup nameKey k a.schemas := by
      have hss : Sorted nameKey s.schemas := hs ▸ ha.schemas
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp nameKey Schema.schemas (fun s l => { s with schemas := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun n => [MigrationOp.createSchema n]) (fun _ => none) some
        (by intro _ _ e; cases e; rfl)
        (b.schemas.filter fun n => (lookup nameKey [n] a.schemas).isNone) (sorted_filter _ hb.schemas)
        (by
          intro n _ s' _ hl
          have : (lookup nameKey [n] s'.schemas).isSome = false := by
            show (lookup nameKey (nameKey n) s'.schemas).isSome = false
            rw [hl]; rfl
          simp only [List.foldlM_cons, List.foldlM_nil, applyOp, this]; rfl)
        s hss (by
          intro n hn
          rw [hs]
          have := (List.mem_filter.mp hn).2
          simpa [nameKey] using this)
      refine ⟨L, by unfold createSchemaOps; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k, hs]
      cases lookup nameKey k (List.filter (fun n => (lookup nameKey [n] a.schemas).isNone) b.schemas) <;> rfl

    theorem nodupB_append_cons : ∀ (l : List String) (v : String) (r : List String),
        nodupB (l ++ v :: r) = true → l.contains v = false
      | [], _, _, _ => rfl
      | x :: l, v, r, h => by
        simp only [List.cons_append, nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
        have ih := nodupB_append_cons l v r h.2
        simp only [List.contains_cons, ih, Bool.or_false]
        by_cases e : x = v
        · subst e; simp at h
        · simp [Ne.symm e]

    theorem prefix_append_drop {l1 l2 : List String} (h : l1.isPrefixOf l2 = true) : l1 ++ l2.drop l1.length = l2 := by
      have hp := List.isPrefixOf_iff_prefix.mp h
      obtain ⟨t, rfl⟩ := hp
      simp

    theorem run_add_values (sc n : String) : ∀ (vs : List String) (s : Schema) (e : EnumDef),
        Sorted enumKey s.enums → lookup enumKey [sc, n] s.enums = some e → nodupB (e.values ++ vs) = true →
        applyPlan s (vs.map (.addEnumValue sc n)) =
          .ok { s with enums := setK enumKey [sc, n] (some { e with values := e.values ++ vs }) s.enums }
      | [], s, e, hs, hl, _ => by
        simp only [List.append_nil, List.map_nil]
        rw [setK_lookup_self hs hl]; rfl
      | v :: rest, s, e, hs, hl, hnd => by
        have hk : enumKey e = [sc, n] := lookup_key hl
        have hc : e.values.contains v = false := nodupB_append_cons _ _ _ hnd
        have hv1 : ∀ x, some { e with values := e.values ++ [v] } = some x → enumKey x = [sc, n] := by
          intro x h; cases h; exact hk
        have hv2 : ∀ x, some { e with values := e.values ++ v :: rest } = some x → enumKey x = [sc, n] := by
          intro x h; cases h; exact hk
        have hstep : applyOp s (.addEnumValue sc n v) =
            .ok { s with enums := setK enumKey [sc, n] (some { e with values := e.values ++ [v] }) s.enums } := by
          simp only [applyOp, hl, hc]; rfl
        have ih := run_add_values sc n rest { s with enums := setK enumKey [sc, n] (some { e with values := e.values ++ [v] }) s.enums }
          { e with values := e.values ++ [v] } (sorted_setK _ _ hs hv1)
          (by rw [lookup_setK _ _ _ _ hv1]; simp) (by simpa using hnd)
        show List.foldlM applyOp s (MigrationOp.addEnumValue sc n v :: rest.map (MigrationOp.addEnumValue sc n)) = _
        rw [List.foldlM_cons, hstep]
        show applyPlan _ _ = _
        rw [ih]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [setK_setK hs hv1 hv2]

    theorem enumKey_eq {e f : EnumDef} (h : enumKey e = enumKey f) : e.schema = f.schema ∧ e.name = f.name := by
      simpa [enumKey] using h

    theorem phase5 (a b : Schema) (hb : WF b) (s : Schema) (hs : Sorted enumKey s.enums)
        (hl : ∀ e ∈ b.enums, lookup enumKey (enumKey e) s.enums = enumMid a e) :
        ∃ L, applyPlan s (createEnumOps a b) = .ok { s with enums := L } ∧ Sorted enumKey L ∧
          ∀ k, lookup enumKey k L = match lookup enumKey k b.enums with
            | some e => some e
            | none => lookup enumKey k s.enums := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp enumKey Schema.enums (fun s l => { s with enums := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun e => match lookup enumKey (enumKey e) a.enums with
          | some ae =>
            if ae.values.isPrefixOf e.values then (e.values.drop ae.values.length).map (.addEnumValue e.schema e.name)
            else []
          | none => [.createEnum e])
        (fun e => enumMid a e) some
        (by intro _ _ e; cases e; rfl)
        b.enums hb.enums
        (by
          intro e he s' hs' hl'
          have hbe : lookup enumKey (enumKey e) b.enums = some e := lookup_sorted_mem hb.enums he
          have create : lookup enumKey (enumKey e) s'.enums = none →
              List.foldlM applyOp s' [MigrationOp.createEnum e] =
                .ok { s' with enums := setK enumKey (enumKey e) (some e) s'.enums } := by
            intro hn
            simp only [List.foldlM_cons, List.foldlM_nil, applyOp, hn]; rfl
          cases hae : lookup enumKey (enumKey e) a.enums with
          | none =>
            simp only [enumMid, hae] at hl' ⊢
            exact create hl'
          | some ae =>
            have hk : enumKey ae = enumKey e := lookup_key hae
            simp only [enumMid, hae] at hl' ⊢
            by_cases hp : ae.values.isPrefixOf e.values = true
            · simp only [hp, ite_true] at hl' ⊢
              have ⟨h1, h2⟩ := enumKey_eq hk
              have hr := run_add_values e.schema e.name (e.values.drop ae.values.length) s' ae hs' hl'
                (by rw [prefix_append_drop hp]; exact hb.values e he)
              rw [prefix_append_drop hp] at hr
              have : { ae with values := e.values } = e := by
                cases ae; cases e; simp_all
              rw [this] at hr
              exact hr
            · simp only [hp, Bool.false_eq_true, ite_false, List.foldlM_nil] at hl' ⊢
              rw [setK_lookup_self hs' hl']; rfl)
        s hs hl
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k]
      cases lookup enumKey k b.enums <;> rfl

    def colEdit : MigrationOp → Option (String × (ColumnDef → ColumnDef))
      | .alterColumnType _ _ col => some (col.name, fun c => { c with dataType := col.dataType, typeRef := col.typeRef })
      | .setColumnDefault _ _ n e => some (n, fun c => { c with defaultExpr := some e })
      | .dropColumnDefault _ _ n => some (n, fun c => { c with defaultExpr := none })
      | .setColumnNotNull _ _ n _ => some (n, fun c => { c with nullable := false })
      | .dropColumnNotNull _ _ n => some (n, fun c => { c with nullable := true })
      | .setColumnExpression _ _ n e => some (n, fun c => { c with generated := some e })
      | .dropColumnExpression _ _ n => some (n, fun c => { c with generated := none })
      | _ => none

    theorem colEdit_step {op : MigrationOp} {x : String} {f : ColumnDef → ColumnDef} (h : colEdit op = some (x, f)) (t : TableDef) :
        tableStep op t = editColumn t x f := by
      cases op <;> simp only [colEdit, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

    theorem colEdit_name {op : MigrationOp} {x : String} {f : ColumnDef → ColumnDef} (h : colEdit op = some (x, f)) (c : ColumnDef) :
        (f c).name = c.name := by
      cases op <;> simp only [colEdit, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

    def editStep (c : ColumnDef) (op : MigrationOp) : ColumnDef :=
      match colEdit op with
      | some (_, f) => f c
      | none => c

    def applyEdits (c : ColumnDef) (ops : List MigrationOp) : ColumnDef := ops.foldl editStep c

    theorem applyEdits_name : ∀ (ops : List MigrationOp) (c : ColumnDef), (applyEdits c ops).name = c.name
      | [], _ => rfl
      | op :: rest, c => by
        show (applyEdits (editStep c op) rest).name = c.name
        rw [applyEdits_name rest]
        unfold editStep
        cases h : colEdit op with
        | none => rfl
        | some p => exact colEdit_name h c

    theorem run_edits (x : String) : ∀ (ops : List MigrationOp), (∀ op ∈ ops, ((colEdit op).map Prod.fst) = some x) →
        ∀ (t : TableDef) (col : ColumnDef), Sorted columnKey t.columns → lookup columnKey [x] t.columns = some col →
        tableRun t ops = .ok { t with columns := setK columnKey [x] (some (applyEdits col ops)) t.columns }
      | [], _, t, col, hs, hl => by
        simp only [applyEdits, List.foldl_nil]
        rw [setK_lookup_self hs hl]; rfl
      | op :: rest, hops, t, col, hs, hl => by
        have hcol : columnKey col = [x] := lookup_key hl
        obtain ⟨⟨x', f⟩, hce, hx⟩ : ∃ p, colEdit op = some p ∧ p.1 = x := by
          have := hops op (by simp)
          cases h : colEdit op with
          | none => rw [h] at this; cases this
          | some p => rw [h] at this; exact ⟨p, rfl, by simpa using this⟩
        simp only at hx
        subst hx
        have hfk : columnKey (f col) = [x'] := by simp only [columnKey, colEdit_name hce] at hcol ⊢; exact hcol
        have hv : ∀ y, some (f col) = some y → columnKey y = [x'] := by intro y e; cases e; exact hfk
        have hstep : tableStep op t = .ok { t with columns := setK columnKey [x'] (some (f col)) t.columns } := by
          rw [colEdit_step hce, editColumn, hl]
        have ih := run_edits x' rest (fun o ho => hops o (by simp [ho]))
          { t with columns := setK columnKey [x'] (some (f col)) t.columns } (f col) (sorted_setK _ _ hs hv)
          (by rw [lookup_setK _ _ _ _ hv]; simp)
        dsimp only at ih
        have hv2 : ∀ y, some (applyEdits (f col) rest) = some y → columnKey y = [x'] := by
          intro y e; cases e
          simp only [columnKey, applyEdits_name] at hfk ⊢; exact hfk
        have hcons : applyEdits col (op :: rest) = applyEdits (f col) rest := by
          show applyEdits (editStep col op) rest = _
          simp only [editStep, hce]
        unfold tableRun
        rw [List.foldlM_cons, hstep]
        show tableRun _ rest = _
        rw [ih, hcons, setK_setK hs hv hv2]

    theorem mem_if_singleton {α : Type} {p : Prop} [Decidable p] {x y : α} (h : y ∈ (if p then [x] else [])) : y = x := by
      split at h <;> simp_all

    theorem applyEdits_append (c : ColumnDef) (xs ys : List MigrationOp) :
        applyEdits c (xs ++ ys) = applyEdits (applyEdits c xs) ys := by
      simp [applyEdits, List.foldl_append]

    theorem alter_ops (sc n : String) (oc c : ColumnDef) (online : Bool) :
        ∀ op ∈ alterColumn sc n oc c online, (colEdit op).map Prod.fst = some c.name := by
      intro op hop
      simp only [alterColumn, List.mem_append] at hop
      rcases hop with (((h | h) | h) | h) | h
      · rw [mem_if_singleton h]; rfl
      · rw [mem_if_singleton h]; rfl
      · split at h
        · rw [mem_if_singleton h]; rfl
        · simp at h
      · split at h
        · rw [mem_if_singleton h]; rfl
        · simp at h
      · split at h
        · simp only [List.mem_singleton] at h; subst h; rfl
        · rw [mem_if_singleton h]; rfl

    theorem alter_result (sc n : String) (oc c : ColumnDef) (online : Bool) (hname : oc.name = c.name)
        (hg : c.generated = none → oc.generated = none) :
        applyEdits oc (alterColumn sc n oc c online) = c := by
      obtain ⟨n1, t1, nl1, d1, r1, g1⟩ := oc
      obtain ⟨n2, t2, nl2, d2, r2, g2⟩ := c
      simp only at hname hg
      subst hname
      simp only [alterColumn, applyEdits_append]
      cases g2 with
      | none =>
        rw [hg rfl]
        by_cases ht : t1 = t2 ∧ r1 = r2
        · obtain ⟨rfl, rfl⟩ := ht
          cases d1 <;> cases d2 <;> cases nl1 <;> cases nl2
          all_goals (try (rename_i x y; by_cases hxy : x = y))
          all_goals simp_all [applyEdits, editStep, colEdit]
        · have ht' : (t1 != t2 || r1 != r2) = true := by
            by_cases h1 : t1 = t2 <;> by_cases h2 : r1 = r2 <;> simp_all
          cases d1 <;> cases d2 <;> cases nl1 <;> cases nl2
          all_goals simp_all [applyEdits, editStep, colEdit]
      | some e2 =>
        by_cases he : g1 = some e2
        · subst he
          by_cases ht : t1 = t2 ∧ r1 = r2
          · obtain ⟨rfl, rfl⟩ := ht
            cases d1 <;> cases d2 <;> cases nl1 <;> cases nl2
            all_goals (try (rename_i x y; by_cases hxy : x = y))
            all_goals simp_all [applyEdits, editStep, colEdit]
          · have ht' : (t1 != t2 || r1 != r2) = true := by
              by_cases h1 : t1 = t2 <;> by_cases h2 : r1 = r2 <;> simp_all
            cases d1 <;> cases d2 <;> cases nl1 <;> cases nl2
            all_goals simp_all [applyEdits, editStep, colEdit]
        · have he' : (g1 != some e2) = true := by simpa using he
          by_cases ht : t1 = t2 ∧ r1 = r2
          · obtain ⟨rfl, rfl⟩ := ht
            cases d1 <;> cases d2 <;> cases nl1 <;> cases nl2
            all_goals (try (rename_i x y; by_cases hxy : x = y))
            all_goals simp_all [applyEdits, editStep, colEdit]
          · have ht' : (t1 != t2 || r1 != r2) = true := by
              by_cases h1 : t1 = t2 <;> by_cases h2 : r1 = r2 <;> simp_all
            cases d1 <;> cases d2 <;> cases nl1 <;> cases nl2
            all_goals simp_all [applyEdits, editStep, colEdit]

    theorem run_alter (sc n : String) (oc c : ColumnDef) (online : Bool) (t : TableDef) (hs : Sorted columnKey t.columns)
        (hl : lookup columnKey [c.name] t.columns = some oc) (hg : c.generated = none → oc.generated = none) :
        tableRun t (alterColumn sc n oc c online) = .ok { t with columns := setK columnKey [c.name] (some c) t.columns } := by
      have hn : oc.name = c.name := by have := lookup_key hl; simpa [columnKey] using this
      rw [run_edits c.name _ (alter_ops sc n oc c online) t oc hs hl, alter_result sc n oc c online hn hg]

    theorem run_addConstraint (sc n : String) (c : ConstraintDef) (nv : Bool) (t : TableDef)
        (hl : lookup constraintKey [c.name] t.constraints = none) :
        tableRun t (addConstraintOps sc n c nv) = .ok { t with constraints := setK constraintKey [c.name] (some c) t.constraints } := by
      have hv : ∀ y, some c = some y → constraintKey y = [c.name] := by intro y e; cases e; rfl
      have hsome : (lookup constraintKey [c.name] (setK constraintKey [c.name] (some c) t.constraints)).isSome = true := by
        rw [lookup_setK _ _ _ _ hv]; simp
      simp [addConstraintOps, tableRun, tableStep, hl, bind, Except.bind]; rfl

    def p6Table (a b : Schema) (bt : TableDef) : TableDef :=
      { bt with constraints := bt.constraints.filter fun c =>
          !isForeignKey c.kind || keptConstraint a b (lookup tableKey (tableKey bt) a.tables) c }

    theorem kept_swap (a b : Schema) {t1 t2 : TableDef} (hk : tableKey t1 = tableKey t2) {c1 c2 : ConstraintDef}
        (h1 : lookup constraintKey [c1.name] t1.constraints = some c1)
        (h2 : lookup constraintKey [c1.name] t2.constraints = some c2) :
        keptConstraint a b (some t2) c1 = keptConstraint a b (some t1) c2 := by
      have hn : constraintKey c2 = [c1.name] := lookup_key h2
      simp only [constraintKey] at hn
      simp only [keptConstraint, h2, hn, h1, hk]
      by_cases e : c2 = c1
      · subst e; rfl
      · rw [beq_false_of_ne (a := some c2) (b := some c1) (by simpa using e), beq_false_of_ne (a := some c1) (b := some c2) (by simpa using Ne.symm e)]; rfl

    theorem hasColumn_iff {t : TableDef} {c : ColumnDef} : hasColumn t c = true ↔ ∃ x, lookup columnKey [c.name] t.columns = some x := by
      unfold hasColumn; cases lookup columnKey [c.name] t.columns <;> simp

    theorem stripExpr_generated (oc c : ColumnDef) (h : c.generated = none) : (stripExpr oc c).generated = none := by
      unfold stripExpr exprDropped
      cases hg : oc.generated <;> simp [hg, h]

    theorem had_some {a b : Schema} {old : TableDef} {c : ColumnDef} (h : hadColumn a b old c = true) :
        ∃ oc, lookup columnKey [c.name] old.columns = some oc := by
      unfold hadColumn at h
      split at h
      · rename_i oc _; exact ⟨oc, by assumption⟩
      · cases h

    theorem midColumn_lookup (a b : Schema) (old bt : TableDef) (hkey : tableKey old = tableKey bt)
        (hoc : Sorted columnKey old.columns) (hbc : Sorted columnKey bt.columns) (c : ColumnDef) (hc : c ∈ bt.columns) :
        lookup columnKey (columnKey c) (old.columns.filterMap (midColumn a b bt)) =
          if hadColumn a b old c then (lookup columnKey [c.name] old.columns).map (fun oc => stripExpr oc c) else none := by
      rw [lookup_filterMap _ (midColumn_key a b bt) _ hoc]
      have hbl : lookup columnKey [c.name] bt.columns = some c := lookup_sorted_mem hbc hc
      unfold hadColumn
      show (lookup columnKey [c.name] old.columns).bind _ = _
      cases ho : lookup columnKey [c.name] old.columns with
      | none => rfl
      | some oc =>
        have hn : [oc.name] = [c.name] := (lookup_key ho : columnKey oc = [c.name])
        simp only [Option.bind, midColumn, hn, hbl, hkey]
        cases colReplaced a b (tableKey bt) oc c <;> rfl

    theorem midColumn_none (a b : Schema) (old bt : TableDef) (hoc : Sorted columnKey old.columns) (k : List String)
        (hk : lookup columnKey k bt.columns = none) :
        lookup columnKey k (old.columns.filterMap (midColumn a b bt)) = none := by
      rw [lookup_filterMap _ (midColumn_key a b bt) _ hoc]
      cases ho : lookup columnKey k old.columns with
      | none => rfl
      | some oc =>
        have hn : [oc.name] = k := (lookup_key ho : columnKey oc = k)
        simp only [Option.bind, midColumn, hn, hk]

    theorem run_p6 (a b : Schema) (old bt : TableDef) (online : Bool)
        (hoc : Sorted columnKey old.columns) (hok : Sorted constraintKey old.constraints)
        (hbc : Sorted columnKey bt.columns) (hbk : Sorted constraintKey bt.constraints)
        (hla : lookup tableKey (tableKey bt) a.tables = some old) :
        tableRun (midTable a b old bt)
          ((bt.columns.filter fun c => c.generated.isNone && !hadColumn a b old c).map (.addColumn bt.schema bt.name) ++
            (bt.columns.filter (hadColumn a b old)).flatMap (fun c =>
              match lookup columnKey [c.name] old.columns with
              | some oc => alterColumn bt.schema bt.name (stripExpr oc c) c online
              | none => []) ++
            (bt.columns.filter fun c => c.generated.isSome && !hadColumn a b old c).map (.addColumn bt.schema bt.name) ++
            (bt.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some old) c).flatMap
              fun c => addConstraintOps bt.schema bt.name c (online && isCheck c.kind)) = .ok (p6Table a b bt) := by
      have hkey : tableKey old = tableKey bt := lookup_key hla
      have hmc : Sorted columnKey (midTable a b old bt).columns := sorted_filterMap _ (midColumn_key a b bt) hoc
      have hmk : Sorted constraintKey (midTable a b old bt).constraints := sorted_filter _ hok
      have hmid := midColumn_lookup a b old bt hkey hoc hbc
      -- step A1: added plain columns
      obtain ⟨C1, hC1, hC1s, hC1k⟩ := run_cols_add bt.schema bt.name
        (bt.columns.filter fun c => c.generated.isNone && !hadColumn a b old c) (sorted_filter _ hbc)
        (midTable a b old bt) hmc (by
          intro c hc
          have hcb := (List.mem_filter.mp hc).1
          have hh : hadColumn a b old c = false := by
            have := (List.mem_filter.mp hc).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.2
          show lookup columnKey (columnKey c) (old.columns.filterMap (midColumn a b bt)) = none
          rw [hmid c hcb, hh]; rfl)
      -- step B: altered columns
      obtain ⟨C2, hC2, hC2s, hC2k⟩ := plan_lens (fun t op => tableStep op t) columnKey TableDef.columns
        (fun t l => { t with columns := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => match lookup columnKey [c.name] old.columns with
          | some oc => alterColumn bt.schema bt.name (stripExpr oc c) c online
          | none => [])
        (fun c => (lookup columnKey [c.name] old.columns).map fun oc => stripExpr oc c) some (by intro _ _ e; cases e; rfl)
        (bt.columns.filter (hadColumn a b old)) (sorted_filter _ hbc)
        (by
          intro c hc s hs hl
          obtain ⟨oc, hoc'⟩ := had_some (List.mem_filter.mp hc).2
          simp only [hoc']
          rw [hoc'] at hl
          simp only [Option.map] at hl
          exact run_alter _ _ (stripExpr oc c) c online s hs hl (stripExpr_generated oc c))
        { midTable a b old bt with columns := C1 } hC1s
        (by
          intro c hc
          have hcb : c ∈ bt.columns := (List.mem_filter.mp hc).1
          have hh : hadColumn a b old c = true := (List.mem_filter.mp hc).2
          show lookup columnKey (columnKey c) C1 = _
          rw [hC1k, lookup_filter _ _ hbc, lookup_sorted_mem hbc hcb]
          simp only [Option.filter, hh, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
          show lookup columnKey (columnKey c) (old.columns.filterMap (midColumn a b bt)) = _
          rw [hmid c hcb, hh]; rfl)
      -- step A2: added generated columns
      obtain ⟨C3, hC3, hC3s, hC3k⟩ := run_cols_add bt.schema bt.name
        (bt.columns.filter fun c => c.generated.isSome && !hadColumn a b old c) (sorted_filter _ hbc)
        { { midTable a b old bt with columns := C1 } with columns := C2 } hC2s (by
          intro c hc
          have hcb := (List.mem_filter.mp hc).1
          have hp := (List.mem_filter.mp hc).2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
          obtain ⟨hgs, hh⟩ := hp
          have hgn : c.generated.isNone = false := by cases e : c.generated <;> simp_all
          show lookup columnKey (columnKey c) C2 = none
          rw [hC2k, lookup_filter _ _ hbc, lookup_sorted_mem hbc hcb]
          simp only [Option.filter, hh, Bool.false_eq_true, ite_false]
          rw [hC1k, lookup_filter _ _ hbc, lookup_sorted_mem hbc hcb]
          simp only [Option.filter, hgn, Bool.false_and, Bool.false_eq_true, ite_false]
          show lookup columnKey (columnKey c) (old.columns.filterMap (midColumn a b bt)) = none
          rw [hmid c hcb, hh]; rfl)
      have hcols : C3 = bt.columns := by
        apply sorted_ext hC3s hbc
        intro k
        rw [hC3k k, hC2k k, hC1k k, lookup_filter _ _ hbc, lookup_filter _ _ hbc, lookup_filter _ _ hbc]
        cases hk0 : lookup columnKey k bt.columns with
        | some c =>
          cases hh : hadColumn a b old c <;> cases hg : c.generated <;> simp [Option.filter, hh, hg]
        | none =>
          simp only [Option.filter]
          exact midColumn_none a b old bt hoc k hk0
      -- step C: added constraints
      obtain ⟨K, hK, hKs, hKk⟩ := plan_lens (fun t op => tableStep op t) constraintKey TableDef.constraints
        (fun t l => { t with constraints := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun c => addConstraintOps bt.schema bt.name c (online && isCheck c.kind)) (fun _ => none) some
        (by intro _ _ e; cases e; rfl)
        (bt.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some old) c) (sorted_filter _ hbk)
        (by
          intro c _ s _ hl
          exact run_addConstraint _ _ c _ s hl)
        { { { midTable a b old bt with columns := C1 } with columns := C2 } with columns := C3 } hmk
        (by
          intro c hc
          have hcb : c ∈ bt.constraints := (List.mem_filter.mp hc).1
          have hnk : keptConstraint a b (some old) c = false := by
            have := (List.mem_filter.mp hc).2; simp at this; simp [this.2]
          show lookup constraintKey [c.name] (old.constraints.filter (keptConstraint a b (some bt))) = none
          rw [lookup_filter _ _ hok]
          cases ho : lookup constraintKey [c.name] old.constraints with
          | none => rfl
          | some oc =>
            have hko : constraintKey oc = [c.name] := lookup_key ho
            simp only [constraintKey] at hko
            have hbl : lookup constraintKey [c.name] bt.constraints = some c := lookup_sorted_mem hbk hcb
            have : keptConstraint a b (some bt) oc = false := by
              rw [kept_swap a b hkey (by rw [hko]; exact ho) (by rw [hko]; exact hbl)]; exact hnk
            simp [Option.filter, this])
      have hcons : K = (p6Table a b bt).constraints := by
        apply sorted_ext hKs (sorted_filter _ hbk)
        intro k
        rw [hKk k]
        simp only
        rw [lookup_filter _ _ hbk, lookup_filter _ _ hbk, hla]
        cases hk : lookup constraintKey k bt.constraints with
        | some c =>
          have hck : constraintKey c = k := lookup_key hk
          simp only [constraintKey] at hck
          have hmid : lookup constraintKey k (midTable a b old bt).constraints =
              if keptConstraint a b (some old) c then some c else none := by
            show lookup constraintKey k (old.constraints.filter (keptConstraint a b (some bt))) = _
            rw [lookup_filter _ _ hok]
            cases ho : lookup constraintKey k old.constraints with
            | none =>
              have : keptConstraint a b (some old) c = false := by simp [keptConstraint, hck, ho]
              simp [this]
            | some oc =>
              have hko : constraintKey oc = k := lookup_key ho
              simp only [constraintKey] at hko
              have hsw : keptConstraint a b (some bt) oc = keptConstraint a b (some old) c :=
                kept_swap a b hkey (by rw [hko]; exact ho) (by rw [hko]; exact hk)
              cases hkc : keptConstraint a b (some old) c
              · simp [Option.filter, hsw, hkc]
              · have : oc = c := by
                  simp [keptConstraint, hck, ho] at hkc; exact hkc.1
                subst this; simp [Option.filter, hsw, hkc]
          rw [hmid]
          cases hf : isForeignKey c.kind <;> cases hkc : keptConstraint a b (some old) c <;> simp [Option.filter, hf, hkc]
        | none =>
          simp only [Option.filter]
          show lookup constraintKey k (old.constraints.filter (keptConstraint a b (some bt))) = none
          rw [lookup_filter _ _ hok]
          cases ho : lookup constraintKey k old.constraints with
          | none => rfl
          | some oc =>
            have hko : constraintKey oc = k := lookup_key ho
            simp only [constraintKey] at hko
            have : keptConstraint a b (some bt) oc = false := by simp [keptConstraint, hko, hk]
            simp [Option.filter, this]
      rw [tableRun_append, tableRun_append, tableRun_append]
      unfold tableRun at *
      rw [hC1, bind_ok, hC2, bind_ok, hC3, bind_ok, hK, hcols, hcons]
      have ⟨h1, h2⟩ : old.schema = bt.schema ∧ old.name = bt.name := by simpa [tableKey] using hkey
      simp [midTable, p6Table, h1, h2]

    theorem alter_table (sc n : String) (oc c : ColumnDef) (online : Bool) :
        ∀ op ∈ alterColumn sc n oc c online, opTable op = some (sc, n) := by
      intro op hop
      simp only [alterColumn, List.mem_append] at hop
      rcases hop with (((h | h) | h) | h) | h
      · rw [mem_if_singleton h]; rfl
      · rw [mem_if_singleton h]; rfl
      · split at h
        · rw [mem_if_singleton h]; rfl
        · simp at h
      · split at h
        · rw [mem_if_singleton h]; rfl
        · simp at h
      · split at h
        · simp only [List.mem_singleton] at h; subst h; rfl
        · rw [mem_if_singleton h]; rfl

    theorem addConstraint_table (sc n : String) (c : ConstraintDef) (nv : Bool) :
        ∀ op ∈ addConstraintOps sc n c nv, opTable op = some (sc, n) := by
      intro op hop
      simp [addConstraintOps] at hop; subst hop; rfl

    theorem phase6 (a b : Schema) (ha : WF a) (hb : WF b) (online : Bool) (s : Schema) (hs : Sorted tableKey s.tables)
        (hl : ∀ k, lookup tableKey k s.tables = (lookup tableKey k a.tables).bind fun t => (lookup tableKey k b.tables).map (midTable a b t)) :
        ∃ L, applyPlan s (createTableOps a b online) = .ok { s with tables := L } ∧ Sorted tableKey L ∧
          ∀ k, lookup tableKey k L = (lookup tableKey k b.tables).map (p6Table a b) := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp tableKey Schema.tables (fun s l => { s with tables := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun t => match lookup tableKey (tableKey t) a.tables with
          | none => [MigrationOp.createTable (stripForeignKeys t)]
          | some old =>
            (t.columns.filter fun c => c.generated.isNone && !hadColumn a b old c).map (.addColumn t.schema t.name) ++
              (t.columns.filter (hadColumn a b old)).flatMap (fun c =>
                match lookup columnKey [c.name] old.columns with
                | some oc => alterColumn t.schema t.name (stripExpr oc c) c online
                | none => []) ++
              (t.columns.filter fun c => c.generated.isSome && !hadColumn a b old c).map (.addColumn t.schema t.name) ++
              (t.constraints.filter fun c => !isForeignKey c.kind && !keptConstraint a b (some old) c).flatMap
                fun c => addConstraintOps t.schema t.name c (online && isCheck c.kind))
        (fun bt => (lookup tableKey (tableKey bt) a.tables).map fun t => midTable a b t bt) (fun bt => some (p6Table a b bt))
        (by intro _ _ e; cases e; rfl)
        b.tables hb.tables
        (by
          intro bt hbt s' hs' hl'
          cases hla : lookup tableKey (tableKey bt) a.tables with
          | none =>
            simp only [hla, Option.map] at hl' ⊢
            have hn : (lookup tableKey (tableKey (stripForeignKeys bt)) s'.tables).isSome = false := by
              show (lookup tableKey (tableKey bt) s'.tables).isSome = false
              rw [hl']; rfl
            have hp : p6Table a b bt = stripForeignKeys bt := by
              simp only [p6Table, stripForeignKeys, hla, keptConstraint, Bool.or_false]
            simp only [List.foldlM_cons, List.foldlM_nil, applyOp, hn, hp]; rfl
          | some old =>
            simp only [hla, Option.map] at hl' ⊢
            have hao : old ∈ a.tables := lookup_mem hla
            apply plan_nested bt.schema bt.name _ (by
                intro op hop
                simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hop
                rcases hop with ((⟨c, _, rfl⟩ | ⟨c, _, hc⟩) | ⟨c, _, rfl⟩) | ⟨c, _, hc⟩
                · rfl
                · split at hc
                  · exact alter_table _ _ _ _ _ op hc
                  · simp at hc
                · rfl
                · exact addConstraint_table _ _ _ _ op hc)
              s' (midTable a b old bt) _ hs' hl'
            exact run_p6 a b old bt online (ha.columns old hao) (ha.constraints old hao)
              (hb.columns bt hbt) (hb.constraints bt hbt) hla)
        s hs (by
          intro bt hbt
          rw [hl, lookup_sorted_mem hb.tables hbt]
          cases lookup tableKey (tableKey bt) a.tables <;> rfl)
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k]
      cases hk : lookup tableKey k b.tables with
      | some bt => rfl
      | none => rw [hl k, hk]; cases lookup tableKey k a.tables <;> rfl

    theorem phase7 (a b : Schema) (hb : WF b) (online : Bool) (s : Schema) (hs : Sorted tableKey s.tables)
        (hl : ∀ k, lookup tableKey k s.tables = (lookup tableKey k b.tables).map (p6Table a b)) :
        ∃ L, applyPlan s (addForeignKeyOps a b online) = .ok { s with tables := L } ∧ Sorted tableKey L ∧
          ∀ k, lookup tableKey k L = lookup tableKey k b.tables := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp tableKey Schema.tables (fun s l => { s with tables := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun t => (t.constraints.filter fun c =>
            isForeignKey c.kind && !keptConstraint a b (lookup tableKey (tableKey t) a.tables) c).flatMap
          fun c => addConstraintOps t.schema t.name c online)
        (fun bt => some (p6Table a b bt)) some (by intro _ _ e; cases e; rfl)
        b.tables hb.tables
        (by
          intro bt hbt s' hs' hl'
          have hbk := hb.constraints bt hbt
          apply plan_nested bt.schema bt.name _ (by
              intro op hop
              simp only [List.mem_flatMap] at hop
              obtain ⟨c, _, hc⟩ := hop
              exact addConstraint_table _ _ _ _ op hc)
            s' (p6Table a b bt) bt hs' hl'
          obtain ⟨K, hK, hKs, hKk⟩ := plan_lens (fun t op => tableStep op t) constraintKey TableDef.constraints
            (fun t l => { t with constraints := l }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
            (fun c => addConstraintOps bt.schema bt.name c online) (fun _ => none) some
            (by intro _ _ e; cases e; rfl)
            (bt.constraints.filter fun c => isForeignKey c.kind && !keptConstraint a b (lookup tableKey (tableKey bt) a.tables) c)
            (sorted_filter _ hbk)
            (by
              intro c _ t _ hl2
              exact run_addConstraint _ _ c _ t hl2)
            (p6Table a b bt) (sorted_filter _ hbk)
            (by
              intro c hc
              have hcb : c ∈ bt.constraints := (List.mem_filter.mp hc).1
              have hp := (List.mem_filter.mp hc).2
              show lookup constraintKey (constraintKey c) (bt.constraints.filter _) = none
              rw [lookup_filter _ _ hbk, lookup_sorted_mem hbk hcb]
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
              simp [Option.filter, hp.1, hp.2])
          unfold tableRun
          rw [hK]
          have : K = bt.constraints := by
            apply sorted_ext hKs hbk
            intro k
            rw [hKk k, lookup_filter _ _ hbk]
            cases hk : lookup constraintKey k bt.constraints with
            | none =>
              simp only [Option.filter]
              show lookup constraintKey k (bt.constraints.filter _) = none
              rw [lookup_filter _ _ hbk, hk]; rfl
            | some c =>
              cases hf : isForeignKey c.kind <;>
                cases hkc : keptConstraint a b (lookup tableKey (tableKey bt) a.tables) c <;> simp [Option.filter, hf, hkc] <;>
                (show lookup constraintKey k (bt.constraints.filter _) = some c
                 rw [lookup_filter _ _ hbk, hk]; simp [Option.filter, hf, hkc])
          rw [this]; rfl)
        s hs (fun bt hbt => by rw [hl, lookup_sorted_mem hb.tables hbt]; rfl)
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k]
      cases hk : lookup tableKey k b.tables with
      | some bt => rfl
      | none => rw [hl k, hk]; rfl

    theorem phase8 (a b : Schema) (hb : WF b) (online : Bool) (s : Schema) (hs : Sorted indexKey s.indexes)
        (hl : ∀ k, lookup indexKey k s.indexes = (lookup indexKey k a.indexes).filter (keptIndex a b b.indexes)) :
        ∃ L, applyPlan s (createIndexOps a b online) = .ok { s with indexes := L } ∧ Sorted indexKey L ∧
          ∀ k, lookup indexKey k L = lookup indexKey k b.indexes := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp indexKey Schema.indexes (fun s l => { s with indexes := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun i => [MigrationOp.createIndex i online]) (fun _ => none) some (by intro _ _ e; cases e; rfl)
        (b.indexes.filter fun i => !keptIndex a b a.indexes i) (sorted_filter _ hb.indexes)
        (by
          intro i _ s' _ hl'
          have hn : (lookup indexKey (indexKey i) s'.indexes).isSome = false := by rw [hl']; rfl
          simp only [List.foldlM_cons, List.foldlM_nil, applyOp, hn]; rfl)
        s hs (by
          intro i hi
          have hib : i ∈ b.indexes := (List.mem_filter.mp hi).1
          have hp := (List.mem_filter.mp hi).2
          rw [hl]
          cases ho : lookup indexKey (indexKey i) a.indexes with
          | none => rfl
          | some j =>
            have hj : indexKey j = indexKey i := lookup_key ho
            have : keptIndex a b b.indexes j = false := by
              by_cases e : j = i
              · rw [e] at ho ⊢
                have he : keptIndex a b b.indexes i = keptIndex a b a.indexes i := by
                  simp only [keptIndex, ho, lookup_sorted_mem hb.indexes hib]
                rw [he]; simpa using hp
              · simp [keptIndex, hj, lookup_sorted_mem hb.indexes hib, Ne.symm e]
            simp [Option.filter, this])
      refine ⟨L, by unfold createIndexOps; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k, lookup_filter _ _ hb.indexes]
      cases hk : lookup indexKey k b.indexes with
      | some i =>
        have hik : indexKey i = k := lookup_key hk
        cases hp : keptIndex a b a.indexes i
        · simp [Option.filter, hp]
        · simp only [Option.filter, hp, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [hl k]
          simp only [keptIndex, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
          obtain ⟨ha', hr⟩ := hp
          rw [hik] at ha'
          simp [Option.filter, ha', keptIndex, hik, hk, hr]
      | none =>
        simp only [Option.filter]
        rw [hl k]
        cases ho : lookup indexKey k a.indexes with
        | none => rfl
        | some j =>
          have hj : indexKey j = k := lookup_key ho
          simp [Option.filter, keptIndex, hj, hk]

    theorem phase9 (a b : Schema) (ha : WF a) (hb : WF b) (s : Schema) (hs : Sorted nameKey s.schemas)
        (hl : ∀ k, lookup nameKey k s.schemas = match lookup nameKey k (b.schemas.filter fun n => (lookup nameKey [n] a.schemas).isNone) with
            | some n => some n
            | none => lookup nameKey k a.schemas) :
        ∃ L, applyPlan s (dropSchemaOps a b) = .ok { s with schemas := L } ∧ Sorted nameKey L ∧
          ∀ k, lookup nameKey k L = lookup nameKey k b.schemas := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp nameKey Schema.schemas (fun s l => { s with schemas := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun n => [MigrationOp.dropSchema n]) some (fun _ => none) (by intro _ _ e; cases e)
        (a.schemas.filter fun n => (lookup nameKey [n] b.schemas).isNone) (sorted_filter _ ha.schemas)
        (by
          intro n _ s' _ hl'
          have hn : (lookup nameKey [n] s'.schemas).isSome = true := by
            show (lookup nameKey (nameKey n) s'.schemas).isSome = true
            rw [hl']; rfl
          simp only [List.foldlM_cons, List.foldlM_nil, applyOp, hn]; rfl)
        s hs (by
          intro n hn
          have hna : n ∈ a.schemas := (List.mem_filter.mp hn).1
          have hp := (List.mem_filter.mp hn).2
          rw [hl, lookup_filter _ _ hb.schemas]
          have : lookup nameKey (nameKey n) b.schemas = none := by simpa [nameKey] using hp
          rw [this]
          exact lookup_sorted_mem ha.schemas hna)
      refine ⟨L, by unfold dropSchemaOps; rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k, lookup_filter _ _ ha.schemas, hl k, lookup_filter _ _ hb.schemas]
      cases hk : lookup nameKey k b.schemas with
      | some n =>
        have hnk : nameKey n = k := lookup_key hk
        cases ho : lookup nameKey k a.schemas with
        | none =>
          have : (lookup nameKey [n] a.schemas).isNone = true := by simp only [nameKey] at hnk; simp [hnk, ho]
          simp [Option.filter, this]
        | some m =>
          have hmk : nameKey m = k := lookup_key ho
          have hmn : m = n := by simp only [nameKey] at hnk hmk; rw [← hnk] at hmk; simpa using hmk
          subst hmn
          have : (lookup nameKey [m] a.schemas).isNone = false := by simp only [nameKey] at hnk; simp [hnk, ho]
          have h2 : (lookup nameKey [m] b.schemas).isNone = false := by simp only [nameKey] at hnk; simp [hnk, hk]
          simp [Option.filter, this, h2]
      | none =>
        simp only [Option.filter]
        cases ho : lookup nameKey k a.schemas with
        | none => rfl
        | some m =>
          have hmk : nameKey m = k := lookup_key ho
          have : (lookup nameKey [m] b.schemas).isNone = true := by simp only [nameKey] at hmk; simp [hmk, hk]
          simp [this]

    theorem applyPlan_flatMap_id {α : Type} (s : Schema) (g : α → List MigrationOp) :
        ∀ (l : List α), (∀ t ∈ l, applyPlan s (g t) = .ok s) → applyPlan s (l.flatMap g) = .ok s
      | [], _ => rfl
      | t :: rest, h => by
        rw [List.flatMap_cons, applyPlan_append, h t (by simp), bind_ok]
        exact applyPlan_flatMap_id s g rest (fun x hx => h x (by simp [hx]))

    theorem run_validate (sc n : String) (t : TableDef) (hs : Sorted constraintKey t.constraints) :
        ∀ (cs : List ConstraintDef), (∀ c ∈ cs, c ∈ t.constraints) →
          tableRun t (cs.map fun c => .validateConstraint sc n c.name) = .ok t
      | [], _ => rfl
      | c :: rest, h => by
        have hc : (lookup constraintKey [c.name] t.constraints).isSome = true := by
          show (lookup constraintKey (constraintKey c) t.constraints).isSome = true
          rw [lookup_sorted_mem hs (h c (by simp))]; rfl
        have ih := run_validate sc n t hs rest (fun x hx => h x (by simp [hx]))
        unfold tableRun at ih ⊢
        simp only [List.map_cons, List.foldlM_cons, tableStep, hc, ite_true]
        exact ih

    theorem phase_validate (a b : Schema) (hb : WF b) (online : Bool) (s : Schema) (hs : s.tables = b.tables) :
        applyPlan s (validateOps a b online) = .ok s := by
      unfold validateOps
      split
      · apply applyPlan_flatMap_id
        intro t ht
        have hst : Sorted tableKey s.tables := hs ▸ hb.tables
        have hl : lookup tableKey [t.schema, t.name] s.tables = some t := by
          rw [hs]; exact lookup_sorted_mem hb.tables ht
        rw [plan_nested t.schema t.name _ (by
            intro op hop; simp only [List.mem_map] at hop; obtain ⟨_, _, rfl⟩ := hop; rfl)
          s t t hst hl (run_validate _ _ t (hb.constraints t ht) _ (fun c hc => (List.mem_filter.mp hc).1)),
          setK_lookup_self hst hl]
      · rfl

    theorem lens_drop {α : Type} (key : α → List String) (get : Schema → List α) (set : Schema → List α → Schema)
        (hgs : ∀ s l, get (set s l) = l) (hss : ∀ s l l', set (set s l) l' = set s l') (hsg : ∀ s, set s (get s) = s)
        (mk : α → MigrationOp)
        (hrun : ∀ x s, lookup key (key x) (get s) = some x → applyOp s (mk x) = .ok (set s (setK key (key x) none (get s))))
        (l : List α) (hl : Sorted key l) (s : Schema) (hs : Sorted key (get s))
        (hin : ∀ x ∈ l, lookup key (key x) (get s) = some x) :
        ∃ L, applyPlan s (l.map mk) = .ok (set s L) ∧ Sorted key L ∧
          ∀ k, lookup key k L = match lookup key k l with | some _ => none | none => lookup key k (get s) := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp key get set hgs hss hsg (fun x => [mk x]) some (fun _ => none)
        (by intro _ _ e; cases e) l hl
        (by intro x _ s' _ h; simp only [List.foldlM_cons, List.foldlM_nil, hrun x s' h]; rfl)
        s hs hin
      refine ⟨L, by rw [map_as_flatMap]; exact hL, hLs, fun k => ?_⟩
      rw [hLk k]

    /-- Objects of `B` that are not kept from `A` are created into a state that holds exactly the objects
        of `A` kept for `B`; the result holds `B`. -/
    theorem lens_kept_create {α : Type} (key : α → List String) (get : Schema → List α) (set : Schema → List α → Schema)
        (hgs : ∀ s l, get (set s l) = l) (hss : ∀ s l l', set (set s l) l' = set s l') (hsg : ∀ s, set s (get s) = s)
        (mk : α → MigrationOp)
        (hrun : ∀ x s, lookup key (key x) (get s) = none → applyOp s (mk x) = .ok (set s (setK key (key x) (some x) (get s))))
        (A B : List α) (hB : Sorted key B) (q : α → Bool) (kA kB : α → Bool)
        (hkA : ∀ x, kA x = true ↔ lookup key (key x) A = some x ∧ q x = true)
        (hkB : ∀ x, kB x = true ↔ lookup key (key x) B = some x ∧ q x = true)
        (s : Schema) (hs : Sorted key (get s)) (hmid : ∀ k, lookup key k (get s) = (lookup key k A).filter kB) :
        applyPlan s ((B.filter fun x => !kA x).map mk) = .ok (set s B) := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp key get set hgs hss hsg (fun x => [mk x]) (fun _ => none) some
        (by intro _ _ e; cases e; rfl) (B.filter fun x => !kA x) (sorted_filter _ hB)
        (by intro x _ s' _ h; simp only [List.foldlM_cons, List.foldlM_nil, hrun x s' h]; rfl)
        s hs (by
          intro x hx
          have hxB := lookup_sorted_mem hB (List.mem_filter.mp hx).1
          have hnk : kA x = false := by simpa using (List.mem_filter.mp hx).2
          rw [hmid]
          cases ha : lookup key (key x) A with
          | none => rfl
          | some y =>
            have hy : key y = key x := lookup_key ha
            cases hky : kB y with
            | false => simp [Option.filter, hky]
            | true =>
              obtain ⟨h1, h2⟩ := (hkB y).mp hky
              rw [hy, hxB] at h1
              have hxy : x = y := Option.some.inj h1
              rw [← hxy] at ha h2
              have := (hkA x).mpr ⟨ha, h2⟩
              rw [hnk] at this; cases this)
      have e : L = B := by
        apply sorted_ext hLs hB
        intro k
        rw [hLk k, lookup_filter _ _ hB, hmid]
        cases hb : lookup key k B with
        | some x =>
          have hx : key x = k := lookup_key hb
          cases hka : kA x with
          | false => simp [Option.filter, hka]
          | true =>
            obtain ⟨h1, h2⟩ := (hkA x).mp hka
            have hkb : kB x = true := (hkB x).mpr ⟨by rw [hx, hb], h2⟩
            rw [hx] at h1
            simp [Option.filter, hka, h1, hkb]
        | none =>
          simp only [Option.filter]
          cases ha : lookup key k A with
          | none => rfl
          | some y =>
            have hy : key y = k := lookup_key ha
            cases hky : kB y with
            | false => simp [hky]
            | true =>
              have := ((hkB y).mp hky).1
              rw [hy, hb] at this; cases this
      rw [e] at hL; rw [map_as_flatMap]; exact hL

    theorem phase_dropTriggers (a b : Schema) (ha : WF a) (s : Schema) (hs : s.triggers = a.triggers) :
        ∃ L, applyPlan s (dropTriggerOps a b) = .ok { s with triggers := L } ∧ Sorted triggerKey L ∧
          ∀ k, lookup triggerKey k L = (lookup triggerKey k a.triggers).filter (keptTrigger a b b.triggers) := by
      obtain ⟨L, hL, hLs, hLk⟩ := lens_drop triggerKey Schema.triggers (fun s l => { s with triggers := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun t => .dropTrigger t.schema t.table t.name)
        (by
          intro x s' h
          have : (lookup triggerKey [x.schema, x.table, x.name] s'.triggers).isSome = true := by
            show (lookup triggerKey (triggerKey x) s'.triggers).isSome = true
            rw [h]; rfl
          simp only [applyOp, this]; rfl)
        (a.triggers.filter fun t => !keptTrigger a b b.triggers t) (sorted_filter _ ha.triggers) s (hs ▸ ha.triggers)
        (by intro x hx; rw [hs]; exact lookup_sorted_mem ha.triggers (List.mem_filter.mp hx).1)
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k, hs, drop_lookup _ ha.triggers k]
      simp

    theorem phase_createTriggers (a b : Schema) (hb : WF b) (s : Schema) (hs : Sorted triggerKey s.triggers)
        (hk : ∀ k, lookup triggerKey k s.triggers = (lookup triggerKey k a.triggers).filter (keptTrigger a b b.triggers)) :
        applyPlan s (createTriggerOps a b) = .ok { s with triggers := b.triggers } :=
      lens_kept_create triggerKey Schema.triggers (fun s l => { s with triggers := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) MigrationOp.createTrigger
        (by intro x s' h; simp only [applyOp, h]; rfl)
        a.triggers b.triggers hb.triggers (fun t => !(tableTouched a b [t.schema, t.table] || triggerFunctionDropped a b t))
        (keptTrigger a b a.triggers) (keptTrigger a b b.triggers)
        (by intro x; simp [keptTrigger]) (by intro x; simp [keptTrigger]) s hs hk

    theorem with_views_self {s : Schema} {l : List ViewDef} (h : s.views = l) : { s with views := l } = s := by
      cases s; cases h; rfl

    theorem phase_dropViews (a b : Schema) (ha : WF a) (s : Schema) (hs : s.views = a.views) :
        ∃ L, applyPlan s (dropViewOps a b) = .ok { s with views := L } ∧ Sorted viewKey L ∧
          ∀ k, lookup viewKey k L = (lookup viewKey k a.views).filter (keptView a b b.views) := by
      unfold dropViewOps
      cases hd : viewsDisturbed a b with
      | true =>
        refine ⟨[], ?_, List.Pairwise.nil, fun k => ?_⟩
        · cases he : a.views.isEmpty with
          | true =>
            have e : a.views = [] := List.isEmpty_iff.mp he
            show Except.ok s = _
            rw [with_views_self (hs.trans e)]
          | false =>
            have hb : (s.views == a.views) = true := by rw [hs]; exact beq_self_eq_true _
            show (applyOp s (.dropViews a.views)).bind (fun s => applyPlan s []) = _
            simp only [applyOp, hb, ite_true]; rfl
        · (cases lookup viewKey k a.views <;> simp [Option.filter, keptView, hd]) <;> rfl
      | false =>
        refine ⟨a.views, ?_, ha.views, fun k => ?_⟩
        · show Except.ok s = _
          rw [with_views_self hs]
        · cases ho : lookup viewKey k a.views with
          | none => rfl
          | some x =>
            have hx : x ∈ a.views := lookup_mem ho
            have h1 : lookup viewKey (viewKey x) b.views = some x := by
              unfold viewsDisturbed at hd
              simp only [Bool.or_eq_false_iff, List.any_eq_false] at hd
              simpa using hd.1.1.1.1 x hx
            simp [Option.filter, keptView, h1, hd]

    theorem phase_createViews (a b : Schema) (hb : WF b) (s : Schema) (hs : Sorted viewKey s.views)
        (hk : ∀ k, lookup viewKey k s.views = (lookup viewKey k a.views).filter (keptView a b b.views)) :
        applyPlan s (createViewOps a b) = .ok { s with views := b.views } :=
      lens_kept_create viewKey Schema.views (fun s l => { s with views := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) MigrationOp.createView
        (by intro x s' h; simp only [applyOp, h]; rfl)
        a.views b.views hb.views (fun _ => !viewsDisturbed a b)
        (keptView a b a.views) (keptView a b b.views)
        (by intro x; simp [keptView]) (by intro x; simp [keptView]) s hs hk

    theorem phase_sequences (a b : Schema) (ha : WF a) (hb : WF b) (s : Schema) (hs : s.sequences = a.sequences) :
        ∃ L, applyPlan s (createSequenceOps a b) = .ok { s with sequences := L } ∧ Sorted sequenceKey L ∧
          ∀ k, lookup sequenceKey k L = match lookup sequenceKey k b.sequences with
            | some q => some q
            | none => lookup sequenceKey k a.sequences := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp sequenceKey Schema.sequences (fun s l => { s with sequences := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (fun q => match lookup sequenceKey (sequenceKey q) a.sequences with
          | some p => if p == q then [] else [.alterSequence q]
          | none => [.createSequence q])
        (fun q => lookup sequenceKey (sequenceKey q) a.sequences) some (by intro _ _ e; cases e; rfl)
        b.sequences hb.sequences
        (by
          intro q _ s' hs' hl'
          cases hp : lookup sequenceKey (sequenceKey q) a.sequences with
          | none =>
            rw [hp] at hl'
            simp only [List.foldlM_cons, List.foldlM_nil, applyOp, hl']; rfl
          | some p =>
            rw [hp] at hl'
            by_cases e : p = q
            · subst e
              simp only [beq_self_eq_true, ite_true, List.foldlM_nil]
              rw [setK_lookup_self hs' hl']; rfl
            · have hne : (p == q) = false := by simpa using e
              simp only [hne, Bool.false_eq_true, ite_false, List.foldlM_cons, List.foldlM_nil, applyOp, hl']; rfl)
        s (hs ▸ ha.sequences) (by intro q _; rw [hs])
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k, hs]
      cases lookup sequenceKey k b.sequences <;> rfl

    theorem phase_dropSequences (a b : Schema) (ha : WF a) (hb : WF b) (s : Schema) (hs : Sorted sequenceKey s.sequences)
        (hk : ∀ k, lookup sequenceKey k s.sequences = match lookup sequenceKey k b.sequences with
            | some q => some q
            | none => lookup sequenceKey k a.sequences) :
        applyPlan s (dropSequenceOps a b) = .ok { s with sequences := b.sequences } := by
      obtain ⟨L, hL, hLs, hLk⟩ := lens_drop sequenceKey Schema.sequences (fun s l => { s with sequences := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun q => .dropSequence q.schema q.name)
        (by
          intro x s' h
          have : (lookup sequenceKey [x.schema, x.name] s'.sequences).isSome = true := by
            show (lookup sequenceKey (sequenceKey x) s'.sequences).isSome = true
            rw [h]; rfl
          simp only [applyOp, this]; rfl)
        (a.sequences.filter fun q => (lookup sequenceKey (sequenceKey q) b.sequences).isNone)
        (sorted_filter _ ha.sequences) s hs
        (by
          intro x hx
          have hn : lookup sequenceKey (sequenceKey x) b.sequences = none := by simpa using (List.mem_filter.mp hx).2
          rw [hk, hn]; exact lookup_sorted_mem ha.sequences (List.mem_filter.mp hx).1)
      have e : L = b.sequences := by
        apply sorted_ext hLs hb.sequences
        intro k
        rw [hLk k, lookup_filter _ _ ha.sequences, hk]
        cases hbk : lookup sequenceKey k b.sequences with
        | some q =>
          cases hak : lookup sequenceKey k a.sequences with
          | none => rfl
          | some p =>
            have hp : sequenceKey p = k := lookup_key hak
            simp [Option.filter, hp, hbk]
        | none =>
          cases hak : lookup sequenceKey k a.sequences with
          | none => rfl
          | some p =>
            have hp : sequenceKey p = k := lookup_key hak
            simp [Option.filter, hp, hbk]
      rw [← e]; exact hL

    /-- The function of `a` left at the key of `f` once the functions with a changed signature are dropped. -/
    def fnMid (a b : Schema) (f : FunctionDef) : Option FunctionDef :=
      match lookup functionKey (functionKey f) a.functions with
      | some g => if functionDropped a b g then none else some g
      | none => none

    theorem phase_dropFunctions (a b : Schema) (ha : WF a) (s : Schema) (hs : s.functions = a.functions) :
        ∃ L, applyPlan s (dropFunctionOps a b) = .ok { s with functions := L } ∧ Sorted functionKey L ∧
          ∀ k, lookup functionKey k L = (lookup functionKey k a.functions).filter fun f =>
            !(functionDropped a b f && ((lookup functionKey (functionKey f) b.functions).isSome || f.afterTables)) := by
      obtain ⟨L, hL, hLs, hLk⟩ := lens_drop functionKey Schema.functions (fun s l => { s with functions := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun f => .dropFunction f.schema f.name f.args false)
        (by
          intro x s' h
          have : (lookup functionKey [x.schema, x.name, x.args] s'.functions).isSome = true := by
            show (lookup functionKey (functionKey x) s'.functions).isSome = true
            rw [h]; rfl
          simp only [applyOp, this]; rfl)
        (a.functions.filter fun f =>
          functionDropped a b f && ((lookup functionKey (functionKey f) b.functions).isSome || f.afterTables))
        (sorted_filter _ ha.functions) s (hs ▸ ha.functions)
        (by intro x hx; rw [hs]; exact lookup_sorted_mem ha.functions (List.mem_filter.mp hx).1)
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k, hs, drop_lookup _ ha.functions k]

    theorem phase_functions (a b : Schema) (hb : WF b) (p : FunctionDef → Bool) (s : Schema)
        (hs : Sorted functionKey s.functions)
        (hin : ∀ f ∈ b.functions.filter p, lookup functionKey (functionKey f) s.functions = fnMid a b f) :
        ∃ L, applyPlan s ((b.functions.filter p).flatMap (functionOps a b)) = .ok { s with functions := L } ∧
          Sorted functionKey L ∧
          ∀ k, lookup functionKey k L = match lookup functionKey k (b.functions.filter p) with
            | some f => some f
            | none => lookup functionKey k s.functions := by
      obtain ⟨L, hL, hLs, hLk⟩ := plan_lens applyOp functionKey Schema.functions (fun s l => { s with functions := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        (functionOps a b) (fnMid a b) some (by intro _ _ e; cases e; rfl)
        (b.functions.filter p) (sorted_filter _ hb.functions)
        (by
          intro f _ s' hs' hl'
          unfold functionOps
          unfold fnMid at hl'
          cases hg : lookup functionKey (functionKey f) a.functions with
          | none =>
            rw [hg] at hl'
            simp only [List.foldlM_cons, List.foldlM_nil, applyOp, hl']; rfl
          | some g =>
            rw [hg] at hl'
            cases hd : functionDropped a b g with
            | true =>
              simp only [hd, ite_true] at hl'
              simp only [hd, ite_true, List.foldlM_cons, List.foldlM_nil, applyOp, hl']; rfl
            | false =>
              simp only [hd, Bool.false_eq_true, ite_false] at hl'
              by_cases e : g = f
              · subst e
                simp only [hd, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, List.foldlM_nil]
                rw [setK_lookup_self hs' hl']; rfl
              · have hne : (g == f) = false := by simpa using e
                simp only [hd, hne, Bool.false_eq_true, ite_false, List.foldlM_cons, List.foldlM_nil, applyOp, hl']
                rfl)
        s hs hin
      refine ⟨L, hL, hLs, fun k => ?_⟩
      rw [hLk k]
      cases lookup functionKey k (b.functions.filter p) <;> rfl

    theorem fnMid_eq (a b : Schema) (hb : WF b) (f : FunctionDef) (hf : f ∈ b.functions) :
        (lookup functionKey (functionKey f) a.functions).filter (fun g =>
          !(functionDropped a b g && ((lookup functionKey (functionKey g) b.functions).isSome || g.afterTables))) =
            fnMid a b f := by
      have hbf := lookup_sorted_mem hb.functions hf
      unfold fnMid
      cases hg : lookup functionKey (functionKey f) a.functions with
      | none => rfl
      | some g =>
        have hk : functionKey g = functionKey f := lookup_key hg
        cases hd : functionDropped a b g <;> simp [Option.filter, hk, hbf, hd]

    theorem phase_dropRemovedFunctions (a b : Schema) (ha : WF a) (hb : WF b) (s : Schema)
        (hs : Sorted functionKey s.functions)
        (hk : ∀ k, lookup functionKey k s.functions =
          match lookup functionKey k (b.functions.filter fun f => f.afterTables) with
          | some f => some f
          | none => match lookup functionKey k (b.functions.filter fun f => !f.afterTables) with
            | some f => some f
            | none => (lookup functionKey k a.functions).filter fun f =>
                !(functionDropped a b f && ((lookup functionKey (functionKey f) b.functions).isSome || f.afterTables))) :
        applyPlan s (dropRemovedFunctionOps a b) = .ok { s with functions := b.functions } := by
      obtain ⟨L, hL, hLs, hLk⟩ := lens_drop functionKey Schema.functions (fun s l => { s with functions := l })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun f => .dropFunction f.schema f.name f.args true)
        (by
          intro x s' h
          have : (lookup functionKey [x.schema, x.name, x.args] s'.functions).isSome = true := by
            show (lookup functionKey (functionKey x) s'.functions).isSome = true
            rw [h]; rfl
          simp only [applyOp, this]; rfl)
        (a.functions.filter fun f => (lookup functionKey (functionKey f) b.functions).isNone && !f.afterTables)
        (sorted_filter _ ha.functions) s hs
        (by
          intro x hx
          have hxa := (List.mem_filter.mp hx).1
          have hp := (List.mem_filter.mp hx).2
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hp
          rw [hk, lookup_filter _ _ hb.functions, lookup_filter _ _ hb.functions, hp.1, lookup_sorted_mem ha.functions hxa]
          simp [Option.filter, functionDropped, hp.1, hp.2])
      have e : L = b.functions := by
        apply sorted_ext hLs hb.functions
        intro k
        rw [hLk k, lookup_filter _ _ ha.functions, hk, lookup_filter _ _ hb.functions, lookup_filter _ _ hb.functions]
        cases hbk : lookup functionKey k b.functions with
        | some f =>
          cases hak : lookup functionKey k a.functions with
          | none => cases hft : f.afterTables <;> simp [Option.filter, hft]
          | some g =>
            have hg : functionKey g = k := lookup_key hak
            cases hft : f.afterTables <;> simp [Option.filter, hft, hg, hbk]
        | none =>
          cases hak : lookup functionKey k a.functions with
          | none => rfl
          | some g =>
            have hg : functionKey g = k := lookup_key hak
            cases hgt : g.afterTables <;> simp [Option.filter, hgt, hg, hbk, functionDropped]
      rw [e] at hL; exact hL

    theorem applyPlan_append_ok {s s' : Schema} {xs : List MigrationOp} (h : applyPlan s xs = .ok s') (ys : List MigrationOp) :
        applyPlan s (xs ++ ys) = applyPlan s' ys := by
      rw [applyPlan_append, h]; rfl

    theorem applyPlan_diffSchema_of_wf (a b : Schema) (online : Bool) (ha : WF a) (hb : WF b) :
        applyPlan a (diffSchema a b online) = .ok b := by
      let p2 : EnumDef → Bool := fun e => (lookup enumKey (enumKey e) b.enums).isNone
      obtain ⟨T0, h0, hT0s, hT0k⟩ := phase0 a b ha
      obtain ⟨R1, hr1, hR1s, hR1k⟩ := phase_dropTriggers a b ha
        ⟨a.schemas, a.enums, a.sequences, T0, a.indexes, a.functions, a.views, a.triggers⟩ rfl
      obtain ⟨V1, hw1, hV1s, hV1k⟩ := phase_dropViews a b ha
        ⟨a.schemas, a.enums, a.sequences, T0, a.indexes, a.functions, a.views, R1⟩ rfl
      obtain ⟨F1, hf1, hF1s, hF1k⟩ := phase_dropFunctions a b ha
        ⟨a.schemas, a.enums, a.sequences, T0, a.indexes, a.functions, V1, R1⟩ rfl
      obtain ⟨I1, h1, hI1s, hI1k⟩ := phase1 a b ha online
        ⟨a.schemas, a.enums, a.sequences, T0, a.indexes, F1, V1, R1⟩ rfl
      obtain ⟨T2, h2, hT2s, hT2k⟩ := phase2 a b ha ⟨a.schemas, a.enums, a.sequences, T0, I1, F1, V1, R1⟩ hT0s hT0k
      obtain ⟨E3, h3, hE3s, hE3k⟩ := phase_recreate a b ha hb ⟨a.schemas, a.enums, a.sequences, T2, I1, F1, V1, R1⟩ rfl
      obtain ⟨S4, h4, hS4s, hS4k⟩ := phase4 a b ha hb ⟨a.schemas, E3, a.sequences, T2, I1, F1, V1, R1⟩ rfl
      obtain ⟨E5, h5, hE5s, hE5k⟩ := phase5 a b hb ⟨S4, E3, a.sequences, T2, I1, F1, V1, R1⟩ hE3s (by
        intro e he
        show lookup enumKey (enumKey e) E3 = _
        rw [hE3k, lookup_sorted_mem hb.enums he])
      obtain ⟨Q5, hq5, hQ5s, hQ5k⟩ := phase_sequences a b ha hb ⟨S4, E5, a.sequences, T2, I1, F1, V1, R1⟩ rfl
      obtain ⟨F5, hf5, hF5s, hF5k⟩ := phase_functions a b hb (fun f => !f.afterTables)
        ⟨S4, E5, Q5, T2, I1, F1, V1, R1⟩ hF1s (by
          intro f hf
          show lookup functionKey (functionKey f) F1 = _
          rw [hF1k]; exact fnMid_eq a b hb f (List.mem_filter.mp hf).1)
      obtain ⟨T6, h6, hT6s, hT6k⟩ := phase6 a b ha hb online ⟨S4, E5, Q5, T2, I1, F5, V1, R1⟩ hT2s hT2k
      obtain ⟨I8, h8, hI8s, hI8k⟩ := phase8 a b hb online ⟨S4, E5, Q5, T6, I1, F5, V1, R1⟩ hI1s hI1k
      obtain ⟨T7, h7, hT7s, hT7k⟩ := phase7 a b hb online ⟨S4, E5, Q5, T6, I8, F5, V1, R1⟩ hT6s hT6k
      have eT : T7 = b.tables := sorted_ext hT7s hb.tables hT7k
      have hv := phase_validate a b hb online ⟨S4, E5, Q5, T7, I8, F5, V1, R1⟩ eT
      obtain ⟨F8, hf8, hF8s, hF8k⟩ := phase_functions a b hb (fun f => f.afterTables)
        ⟨S4, E5, Q5, T7, I8, F5, V1, R1⟩ hF5s (by
          intro f hf
          have hft : f.afterTables = true := (List.mem_filter.mp hf).2
          show lookup functionKey (functionKey f) F5 = _
          rw [hF5k, lookup_filter _ _ hb.functions, lookup_sorted_mem hb.functions (List.mem_filter.mp hf).1]
          simp only [Option.filter, hft, Bool.not_true, Bool.false_eq_true, ite_false]
          show lookup functionKey (functionKey f) F1 = _
          rw [hF1k]; exact fnMid_eq a b hb f (List.mem_filter.mp hf).1)
      have hw8 := phase_createViews a b hb ⟨S4, E5, Q5, T7, I8, F8, V1, R1⟩ hV1s hV1k
      have hr8 := phase_createTriggers a b hb ⟨S4, E5, Q5, T7, I8, F8, b.views, R1⟩ hR1s hR1k
      have hf9 := phase_dropRemovedFunctions a b ha hb ⟨S4, E5, Q5, T7, I8, F8, b.views, b.triggers⟩ hF8s (by
        intro k
        show lookup functionKey k F8 = _
        have h5k := hF5k k
        have h1k := hF1k k
        simp only at h5k
        rw [hF8k]
        simp only
        rw [h5k, h1k])
      have hq9 := phase_dropSequences a b ha hb ⟨S4, E5, Q5, T7, I8, b.functions, b.views, b.triggers⟩ hQ5s hQ5k
      obtain ⟨E9, h9, hE9s, hE9k⟩ := phase3 a ha p2 ⟨S4, E5, b.sequences, T7, I8, b.functions, b.views, b.triggers⟩ hE5s (by
        intro e he hp
        have hbn : lookup enumKey (enumKey e) b.enums = none := by simpa [p2] using hp
        show lookup enumKey (enumKey e) E5 = _
        rw [hE5k, hbn]
        show lookup enumKey (enumKey e) E3 = _
        rw [hE3k, hbn, lookup_sorted_mem ha.enums he])
      obtain ⟨S10, h10, hS10s, hS10k⟩ := phase9 a b ha hb ⟨S4, E9, b.sequences, T7, I8, b.functions, b.views, b.triggers⟩ hS4s hS4k
      have c0 : applyPlan a (dropForeignKeyOps a b) =
          .ok ⟨a.schemas, a.enums, a.sequences, T0, a.indexes, a.functions, a.views, a.triggers⟩ := h0
      have c1 := (applyPlan_append_ok c0 (dropTriggerOps a b)).trans hr1
      have c2 := (applyPlan_append_ok c1 (dropViewOps a b)).trans hw1
      have c3 := (applyPlan_append_ok c2 (dropFunctionOps a b)).trans hf1
      have c4 := (applyPlan_append_ok c3 (dropIndexOps a b online)).trans h1
      have c5 := (applyPlan_append_ok c4 (dropTableOps a b)).trans h2
      have c6 := (applyPlan_append_ok c5 (recreateEnumOps a b)).trans h3
      have c7 := (applyPlan_append_ok c6 (createSchemaOps a b)).trans h4
      have c8 := (applyPlan_append_ok c7 (createEnumOps a b)).trans h5
      have c9 := (applyPlan_append_ok c8 (createSequenceOps a b)).trans hq5
      have c10 := (applyPlan_append_ok c9 (createEarlyFunctionOps a b)).trans hf5
      have c11 := (applyPlan_append_ok c10 (createTableOps a b online)).trans h6
      have c12 := (applyPlan_append_ok c11 (createIndexOps a b online)).trans h8
      have c13 := (applyPlan_append_ok c12 (addForeignKeyOps a b online)).trans h7
      have c14 := (applyPlan_append_ok c13 (validateOps a b online)).trans hv
      have c15 := (applyPlan_append_ok c14 (createLateFunctionOps a b)).trans hf8
      have c16 := (applyPlan_append_ok c15 (createViewOps a b)).trans hw8
      have c17 := (applyPlan_append_ok c16 (createTriggerOps a b)).trans hr8
      have c18 := (applyPlan_append_ok c17 (dropRemovedFunctionOps a b)).trans hf9
      have c19 := (applyPlan_append_ok c18 (dropSequenceOps a b)).trans hq9
      have c20 := (applyPlan_append_ok c19 (dropRemovedEnumOps a b)).trans h9
      have c21 := (applyPlan_append_ok c20 (dropSchemaOps a b)).trans h10
      unfold diffSchema
      rw [c21]
      have eS : S10 = b.schemas := sorted_ext hS10s hb.schemas hS10k
      have eI : I8 = b.indexes := sorted_ext hI8s hb.indexes hI8k
      have eE : E9 = b.enums := by
        apply sorted_ext hE9s hb.enums
        intro k
        rw [hE9k k, lookup_filter _ _ ha.enums]
        show _ = lookup enumKey k b.enums
        cases hk : lookup enumKey k b.enums with
        | some e =>
          show _ = some e
          have : (lookup enumKey k a.enums).filter p2 = none := by
            cases ho : lookup enumKey k a.enums with
            | none => rfl
            | some x =>
              have hx : enumKey x = k := lookup_key ho
              simp [Option.filter, p2, hx, hk]
          rw [this]
          show lookup enumKey k E5 = _
          rw [hE5k, hk]
        | none =>
          cases ho : lookup enumKey k a.enums with
          | some x =>
            have hx : enumKey x = k := lookup_key ho
            simp [Option.filter, p2, hx, hk]
          | none =>
            show lookup enumKey k E5 = _
            rw [hE5k, hk]
            show lookup enumKey k E3 = _
            rw [hE3k, hk, ho]
      subst eS eT eI eE
      rfl

    theorem applyPlan_diffSchema (a b : Schema) (online : Bool) (ha : WellFormed a) (hb : WellFormed b) :
        applyPlan a (diffSchema a b online) = .ok b :=
      applyPlan_diffSchema_of_wf a b online (wf_of_wellFormed ha) (wf_of_wellFormed hb)


    theorem alterColumn_self (sc n : String) (c : ColumnDef) (online : Bool) : alterColumn sc n c c online = [] := by
      obtain ⟨n1, t1, nl1, d1, r1, g1⟩ := c
      cases nl1 <;> cases d1 <;> cases g1 <;> simp [alterColumn]

    theorem recreated_self {s : Schema} (k : List String) : recreatedEnum s s k = false := by
      unfold recreatedEnum
      cases h : lookup enumKey k s.enums with
      | none => rfl
      | some e =>
        have hk : enumKey e = k := lookup_key h
        simp [enumKept, hk, h]

    theorem swapped_self {s : Schema} (k : List String) : swappedTable s s k = false := by
      unfold swappedTable
      cases lookup tableKey k s.tables with
      | none => rfl
      | some t => simp [recreated_self]

    theorem retyped_self {s : Schema} (hs : WF s) (k : List String) : retypedTable s s k = false := by
      unfold retypedTable
      cases h : lookup tableKey k s.tables with
      | none => rfl
      | some t =>
        simp only [List.any_eq_false]
        intro c hc
        rw [show [c.name] = columnKey c from rfl, lookup_sorted_mem (hs.columns t (lookup_mem h)) hc]
        simp [colRetyped, recreated_self]

    theorem tableChanged_self {s : Schema} (hs : WF s) (k : List String) : tableChanged s s k = false := by
      unfold tableChanged
      cases h : lookup tableKey k s.tables with
      | none => rfl
      | some t =>
        simp only [retyped_self hs, Bool.or_false, List.any_eq_false]
        intro c hc
        rw [show [c.name] = columnKey c from rfl, lookup_sorted_mem (hs.columns t (lookup_mem h)) hc]
        simp

    theorem gainsGenerated_self {s : Schema} (hs : WF s) (k : List String) : gainsGenerated s s k = false := by
      unfold gainsGenerated
      cases h : lookup tableKey k s.tables with
      | none => rfl
      | some t =>
        simp only [List.any_eq_false]
        intro c hc
        rw [show [c.name] = columnKey c from rfl, lookup_sorted_mem (hs.columns t (lookup_mem h)) hc]
        cases hg : c.generated <;> simp [hg]

    theorem colReplaced_self {s : Schema} (hs : WF s) (k : List String) (c : ColumnDef) : colReplaced s s k c c = false := by
      cases h : c.generated <;> simp [colReplaced, h, tableChanged_self hs, gainsGenerated_self hs]

    theorem replacedTable_self {s : Schema} (hs : WF s) (k : List String) : replacedTable s s k = false := by
      unfold replacedTable
      cases h : lookup tableKey k s.tables with
      | none => rfl
      | some t =>
        simp only [List.any_eq_false]
        intro c hc
        rw [show [c.name] = columnKey c from rfl, lookup_sorted_mem (hs.columns t (lookup_mem h)) hc]
        simp [colReplaced_self hs]

    theorem generatedChanged_self {s : Schema} (hs : WF s) (k : List String) : generatedChanged s s k = false := by
      unfold generatedChanged
      cases h : lookup tableKey k s.tables with
      | none => rfl
      | some t =>
        simp only [List.any_eq_false]
        intro c hc
        rw [show [c.name] = columnKey c from rfl, lookup_sorted_mem (hs.columns t (lookup_mem h)) hc]
        simp

    theorem keysChanged_self {s : Schema} (hs : WF s) (k : List String) : keysChanged s s k = false := by
      unfold keysChanged
      rw [swapped_self, replacedTable_self hs, Bool.or_false, Bool.or_false, Bool.or_eq_false_iff]
      constructor
      · cases h : lookup tableKey k s.tables with
        | none => rfl
        | some t =>
          simp only [List.any_eq_false]
          intro c hc
          simp [sameConstraint, show [c.name] = constraintKey c from rfl, lookup_sorted_mem (hs.constraints t (lookup_mem h)) hc]
      · simp only [List.any_eq_false]
        intro i hi
        simp [lookup_sorted_mem hs.indexes hi]

    theorem rebuild_self {s : Schema} (hs : WF s) (k : List String) (c : ConstraintDef) : rebuildConstraint s s k c = false := by
      unfold rebuildConstraint
      rw [replacedTable_self hs, Bool.false_or]
      split
      · exact retyped_self hs k
      · rw [keysChanged_self hs, swapped_self]; rfl
      · rfl

    theorem kept_self {s : Schema} (hws : WF s) {t : TableDef} {c : ConstraintDef} (hs : Sorted constraintKey t.constraints)
        (hc : c ∈ t.constraints) : keptConstraint s s (some t) c = true := by
      simp [keptConstraint, show [c.name] = constraintKey c from rfl, lookup_sorted_mem hs hc, rebuild_self hws]

    theorem tableTouched_self {s : Schema} (hs : WF s) (k : List String) : tableTouched s s k = false := by
      simp [tableTouched, tableChanged_self hs, generatedChanged_self hs]

    theorem enumKept_self {s : Schema} (hs : WF s) {e : EnumDef} (he : e ∈ s.enums) : enumKept s e = true := by
      simp [enumKept, lookup_sorted_mem hs.enums he]

    theorem lateDisturbed_self {s : Schema} (hs : WF s) : lateDisturbed s s = false := by
      unfold lateDisturbed
      simp only [Bool.or_eq_false_iff, List.any_eq_false]
      exact ⟨fun t _ => by simp [tableTouched_self hs], fun e he => by simp [enumKept_self hs he]⟩

    theorem functionDropped_self {s : Schema} (hs : WF s) {f : FunctionDef} (hf : f ∈ s.functions) :
        functionDropped s s f = false := by
      simp [functionDropped, lookup_sorted_mem hs.functions hf, lateDisturbed_self hs]

    theorem tableWidened_self {s : Schema} (hs : WF s) (k : List String) : tableWidened s s k = false := by
      unfold tableWidened
      cases h : lookup tableKey k s.tables with
      | none => rfl
      | some t =>
        simp only [List.any_eq_false]
        intro c hc
        rw [show [c.name] = columnKey c from rfl, lookup_sorted_mem (hs.columns t (lookup_mem h)) hc]
        simp

    theorem triggerFunctionDropped_self {s : Schema} (hs : WF s) (t : TriggerDef) : triggerFunctionDropped s s t = false := by
      unfold triggerFunctionDropped
      cases h : lookup functionKey t.function s.functions with
      | none => rfl
      | some f => exact functionDropped_self hs (lookup_mem h)

    theorem viewsDisturbed_self {s : Schema} (hs : WF s) : viewsDisturbed s s = false := by
      unfold viewsDisturbed
      simp only [Bool.or_eq_false_iff, List.any_eq_false]
      refine ⟨⟨⟨⟨fun v hv => ?_, fun t _ => ?_⟩, fun e he => ?_⟩, fun q hq => ?_⟩, fun f hf => ?_⟩
      · simp [lookup_sorted_mem hs.views hv]
      · simp [tableTouched_self hs, tableWidened_self hs]
      · simp [enumKept_self hs he]
      · simp [lookup_sorted_mem hs.sequences hq]
      · simp [functionDropped_self hs hf]

    theorem diffSchema_self_empty_of_wf (s : Schema) (online : Bool) (hs : WF s) : diffSchema s s online = [] := by
      have hT : ∀ t ∈ s.tables, lookup tableKey (tableKey t) s.tables = some t := fun t ht => lookup_sorted_mem hs.tables ht
      have hcl : ∀ t ∈ s.tables, ∀ c ∈ t.columns, lookup columnKey [c.name] t.columns = some c :=
        fun t ht c hc => lookup_sorted_mem (hs.columns t ht) hc
      have hkeep : ∀ t ∈ s.tables, ∀ c ∈ t.columns, keepsColumn s s t c = true := by
        intro t ht c hc
        simp [keepsColumn, midColumn, hcl t ht c hc, colReplaced_self hs]
      have hdrop : ∀ t ∈ s.tables, ∀ c ∈ t.columns, dropsExpression t c = false := by
        intro t ht c hc
        simp [dropsExpression, hcl t ht c hc, exprDropped]
      have hhad : ∀ t ∈ s.tables, ∀ c ∈ t.columns, hadColumn s s t c = true := by
        intro t ht c hc
        simp [hadColumn, hcl t ht c hc, colReplaced_self hs]
      have e1 : dropForeignKeyOps s s = [] := by
        simp only [dropForeignKeyOps, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro t ht c hc; simp [hT t ht, kept_self hs (hs.constraints t ht) hc]
      have e2 : dropIndexOps s s online = [] := by
        simp only [dropIndexOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro i hi; simp [keptIndex, lookup_sorted_mem hs.indexes hi, retyped_self hs, replacedTable_self hs]
      have e3 : dropTableOps s s = [] := by
        simp only [dropTableOps, List.flatMap_eq_nil_iff]
        intro t ht
        simp only [hT t ht, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        refine ⟨⟨⟨fun c hc => by simp [kept_self hs (hs.constraints t ht) hc], fun c hc => by simp [hdrop t ht c hc]⟩,
          fun c hc => by simp [hkeep t ht c hc]⟩, fun c hc => by simp [hkeep t ht c hc]⟩
      have e4 : recreateEnumOps s s = [] := by
        simp only [recreateEnumOps, List.flatMap_eq_nil_iff]
        intro e he; simp [lookup_sorted_mem hs.enums he]
      have e5 : createSchemaOps s s = [] := by
        simp only [createSchemaOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro n hn; simp [show [n] = nameKey n from rfl, lookup_sorted_mem hs.schemas hn]
      have e6 : createEnumOps s s = [] := by
        simp only [createEnumOps, List.flatMap_eq_nil_iff]
        intro e he; simp [lookup_sorted_mem hs.enums he]
      have e7 : createTableOps s s online = [] := by
        simp only [createTableOps, List.flatMap_eq_nil_iff]
        intro t ht
        simp only [hT t ht, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.flatMap_eq_nil_iff]
        refine ⟨⟨⟨fun c hc => by simp [hhad t ht c hc], fun c hc => ?_⟩, fun c hc => by simp [hhad t ht c hc]⟩,
          fun c hc => by
            have h1 := (List.mem_filter.mp hc).1
            have h2 := (List.mem_filter.mp hc).2
            simp [kept_self hs (hs.constraints t ht) h1] at h2⟩
        have hc' := (List.mem_filter.mp hc).1
        have hse : stripExpr c c = c := by
          unfold stripExpr exprDropped; cases c.generated <;> simp
        simp [hcl t ht c hc', hse, alterColumn_self]
      have e8 : createIndexOps s s online = [] := by
        simp only [createIndexOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro i hi; simp [keptIndex, lookup_sorted_mem hs.indexes hi, retyped_self hs, replacedTable_self hs]
      have e9 : addForeignKeyOps s s online = [] := by
        simp only [addForeignKeyOps, List.flatMap_eq_nil_iff]
        intro t ht
        simp only [hT t ht]
        intro c hc
        have hc' := (List.mem_filter.mp hc).1
        have := (List.mem_filter.mp hc).2
        simp [kept_self hs (hs.constraints t ht) hc'] at this
      have e10 : validateOps s s online = [] := by
        unfold validateOps
        split
        · simp only [List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro t ht c hc
          simp [hT t ht, kept_self hs (hs.constraints t ht) hc]
        · rfl
      have e11 : dropRemovedEnumOps s s = [] := by
        simp only [dropRemovedEnumOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro e he; simp [lookup_sorted_mem hs.enums he]
      have e12 : dropSchemaOps s s = [] := by
        simp only [dropSchemaOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro n hn; simp [show [n] = nameKey n from rfl, lookup_sorted_mem hs.schemas hn]
      have eR : dropTriggerOps s s = [] := by
        simp only [dropTriggerOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro t ht
        simp [keptTrigger, lookup_sorted_mem hs.triggers ht, tableTouched_self hs, triggerFunctionDropped_self hs]
      have eV : dropViewOps s s = [] := by simp [dropViewOps, viewsDisturbed_self hs]
      have eF : dropFunctionOps s s = [] := by
        simp only [dropFunctionOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro f hf; simp [functionDropped_self hs hf]
      have eQ : createSequenceOps s s = [] := by
        simp only [createSequenceOps, List.flatMap_eq_nil_iff]
        intro q hq; simp [lookup_sorted_mem hs.sequences hq]
      have fOps : ∀ f ∈ s.functions, functionOps s s f = [] := by
        intro f hf; simp [functionOps, lookup_sorted_mem hs.functions hf, functionDropped_self hs hf]
      have eFe : createEarlyFunctionOps s s = [] := by
        simp only [createEarlyFunctionOps, List.flatMap_eq_nil_iff]
        intro f hf; exact fOps f (List.mem_filter.mp hf).1
      have eFl : createLateFunctionOps s s = [] := by
        simp only [createLateFunctionOps, List.flatMap_eq_nil_iff]
        intro f hf; exact fOps f (List.mem_filter.mp hf).1
      have eVc : createViewOps s s = [] := by
        simp only [createViewOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro v hv; simp [keptView, lookup_sorted_mem hs.views hv, viewsDisturbed_self hs]
      have eRc : createTriggerOps s s = [] := by
        simp only [createTriggerOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro t ht
        simp [keptTrigger, lookup_sorted_mem hs.triggers ht, tableTouched_self hs, triggerFunctionDropped_self hs]
      have eFd : dropRemovedFunctionOps s s = [] := by
        simp only [dropRemovedFunctionOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro f hf; simp [lookup_sorted_mem hs.functions hf]
      have eQd : dropSequenceOps s s = [] := by
        simp only [dropSequenceOps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro q hq; simp [lookup_sorted_mem hs.sequences hq]
      unfold diffSchema
      rw [e1, eR, eV, eF, e2, e3, e4, e5, e6, eQ, eFe, e7, e8, e9, e10, eFl, eVc, eRc, eFd, eQd, e11, e12]
      rfl

    theorem diffSchema_self_empty (s : Schema) (online : Bool) (hs : WellFormed s) : diffSchema s s online = [] :=
      diffSchema_self_empty_of_wf s online (wf_of_wellFormed hs)

    theorem map_const_phase {l : List MigrationOp} {p : Nat} (h : ∀ op ∈ l, opPhase op = p) :
        l.map opPhase = List.replicate l.length p := by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.length_cons, List.replicate_succ]
        rw [h x (by simp), ih (fun o ho => h o (by simp [ho]))]

    theorem phase_dropForeignKeyOps (a b : Schema) : ∀ op ∈ dropForeignKeyOps a b, opPhase op = 0 := by
      intro op hop; simp only [dropForeignKeyOps, List.mem_flatMap, List.mem_map] at hop
      obtain ⟨_, _, _, _, rfl⟩ := hop; rfl

    theorem phase_dropIndexOps (a b : Schema) (online : Bool) : ∀ op ∈ dropIndexOps a b online, opPhase op = 0 := by
      intro op hop; simp only [dropIndexOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropTableOps (a b : Schema) : ∀ op ∈ dropTableOps a b, opPhase op = 0 := by
      intro op hop; simp only [dropTableOps, List.mem_flatMap] at hop
      obtain ⟨t, _, h⟩ := hop
      split at h
      · simp at h; subst h; rfl
      · simp only [List.mem_append, List.mem_map] at h
        rcases h with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl

    theorem phase_recreateEnumOps (a b : Schema) : ∀ op ∈ recreateEnumOps a b, opPhase op = 1 := by
      intro op hop; simp only [recreateEnumOps, List.mem_flatMap] at hop
      obtain ⟨e, _, h⟩ := hop
      split at h
      · split at h
        · simp at h
        · simp at h; subst h; rfl
      · simp at h

    theorem phase_createSchemaOps (a b : Schema) : ∀ op ∈ createSchemaOps a b, opPhase op = 2 := by
      intro op hop; simp only [createSchemaOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_createEnumOps (a b : Schema) : ∀ op ∈ createEnumOps a b, opPhase op = 3 := by
      intro op hop; simp only [createEnumOps, List.mem_flatMap] at hop
      obtain ⟨e, _, h⟩ := hop
      split at h
      · split at h
        · simp only [List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; rfl
        · simp at h
      · simp at h; subst h; rfl

    theorem phase_addConstraintOps (sc n : String) (c : ConstraintDef) (nv : Bool) :
        ∀ op ∈ addConstraintOps sc n c nv, opPhase op = if isForeignKey c.kind then 6 else 4 := by
      intro op hop
      simp [addConstraintOps] at hop; subst hop; rfl

    theorem phase_alterColumn (sc n : String) (oc c : ColumnDef) (online : Bool) :
        ∀ op ∈ alterColumn sc n oc c online, opPhase op = 4 := by
      intro op hop
      simp only [alterColumn, List.mem_append] at hop
      rcases hop with (((h | h) | h) | h) | h
      · rw [mem_if_singleton h]; rfl
      · rw [mem_if_singleton h]; rfl
      · split at h
        · rw [mem_if_singleton h]; rfl
        · simp at h
      · split at h
        · rw [mem_if_singleton h]; rfl
        · simp at h
      · split at h
        · simp only [List.mem_singleton] at h; subst h; rfl
        · rw [mem_if_singleton h]; rfl

    theorem phase_createTableOps (a b : Schema) (online : Bool) : ∀ op ∈ createTableOps a b online, opPhase op = 4 := by
      intro op hop; simp only [createTableOps, List.mem_flatMap] at hop
      obtain ⟨t, _, h⟩ := hop
      split at h
      · simp at h; subst h; rfl
      · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at h
        rcases h with ((⟨_, _, rfl⟩ | ⟨c, _, hc⟩) | ⟨_, _, rfl⟩) | ⟨c, hc0, hc⟩
        · rfl
        · split at hc
          · exact phase_alterColumn _ _ _ _ _ op hc
          · simp at hc
        · rfl
        · have hf : isForeignKey c.kind = false := by
            have := (List.mem_filter.mp hc0).2; simp at this; simp [this.1]
          rw [phase_addConstraintOps _ _ _ _ op hc, hf]; rfl

    theorem phase_addForeignKeyOps (a b : Schema) (online : Bool) : ∀ op ∈ addForeignKeyOps a b online, opPhase op = 6 := by
      intro op hop; simp only [addForeignKeyOps, List.mem_flatMap] at hop
      obtain ⟨_, _, c, hc0, hc⟩ := hop
      have hf : isForeignKey c.kind = true := by
        have := (List.mem_filter.mp hc0).2; simp at this; exact this.1
      rw [phase_addConstraintOps _ _ _ _ op hc, hf]; rfl

    theorem phase_validateOps (a b : Schema) (online : Bool) : ∀ op ∈ validateOps a b online, opPhase op = 7 := by
      intro op hop; unfold validateOps at hop
      split at hop
      · simp only [List.mem_flatMap, List.mem_map] at hop
        obtain ⟨_, _, _, _, rfl⟩ := hop; rfl
      · simp at hop

    theorem phase_createIndexOps (a b : Schema) (online : Bool) : ∀ op ∈ createIndexOps a b online, opPhase op = 5 := by
      intro op hop; simp only [createIndexOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropRemovedEnumOps (a b : Schema) : ∀ op ∈ dropRemovedEnumOps a b, opPhase op = 9 := by
      intro op hop; simp only [dropRemovedEnumOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropSchemaOps (a b : Schema) : ∀ op ∈ dropSchemaOps a b, opPhase op = 10 := by
      intro op hop; simp only [dropSchemaOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropTriggerOps (a b : Schema) : ∀ op ∈ dropTriggerOps a b, opPhase op = 0 := by
      intro op hop; simp only [dropTriggerOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropViewOps (a b : Schema) : ∀ op ∈ dropViewOps a b, opPhase op = 0 := by
      intro op hop; unfold dropViewOps at hop
      split at hop
      · simp only [List.mem_singleton] at hop; subst hop; rfl
      · simp at hop

    theorem phase_dropFunctionOps (a b : Schema) : ∀ op ∈ dropFunctionOps a b, opPhase op = 0 := by
      intro op hop; simp only [dropFunctionOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_createSequenceOps (a b : Schema) : ∀ op ∈ createSequenceOps a b, opPhase op = 3 := by
      intro op hop; simp only [createSequenceOps, List.mem_flatMap] at hop
      obtain ⟨q, _, h⟩ := hop
      split at h
      · split at h
        · simp at h
        · simp only [List.mem_singleton] at h; subst h; rfl
      · simp only [List.mem_singleton] at h; subst h; rfl

    theorem phase_functionOps (a b : Schema) (f : FunctionDef) :
        ∀ op ∈ functionOps a b f, opPhase op = if f.afterTables then 8 else 3 := by
      intro op hop
      unfold functionOps at hop
      split at hop
      · split at hop
        · simp only [List.mem_singleton] at hop; subst hop; rfl
        · split at hop
          · simp at hop
          · simp only [List.mem_singleton] at hop; subst hop; rfl
      · simp only [List.mem_singleton] at hop; subst hop; rfl

    theorem phase_createEarlyFunctionOps (a b : Schema) : ∀ op ∈ createEarlyFunctionOps a b, opPhase op = 3 := by
      intro op hop; simp only [createEarlyFunctionOps, List.mem_flatMap, List.mem_filter] at hop
      obtain ⟨f, ⟨_, hf⟩, h⟩ := hop
      rw [phase_functionOps _ _ _ op h]; simp at hf; simp [hf]

    theorem phase_createLateFunctionOps (a b : Schema) : ∀ op ∈ createLateFunctionOps a b, opPhase op = 8 := by
      intro op hop; simp only [createLateFunctionOps, List.mem_flatMap, List.mem_filter] at hop
      obtain ⟨f, ⟨_, hf⟩, h⟩ := hop
      rw [phase_functionOps _ _ _ op h]; simp [hf]

    theorem phase_createViewOps (a b : Schema) : ∀ op ∈ createViewOps a b, opPhase op = 8 := by
      intro op hop; simp only [createViewOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_createTriggerOps (a b : Schema) : ∀ op ∈ createTriggerOps a b, opPhase op = 8 := by
      intro op hop; simp only [createTriggerOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropRemovedFunctionOps (a b : Schema) : ∀ op ∈ dropRemovedFunctionOps a b, opPhase op = 9 := by
      intro op hop; simp only [dropRemovedFunctionOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    theorem phase_dropSequenceOps (a b : Schema) : ∀ op ∈ dropSequenceOps a b, opPhase op = 9 := by
      intro op hop; simp only [dropSequenceOps, List.mem_map] at hop
      obtain ⟨_, _, rfl⟩ := hop; rfl

    /-- A list of phases that is ordered and bounded by `p`. -/
    def OrderedUpTo (l : List Nat) (p : Nat) : Prop := l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, x ≤ p

    theorem ordered_start {l : List MigrationOp} {p : Nat} (h : ∀ op ∈ l, opPhase op = p) : OrderedUpTo (l.map opPhase) p := by
      rw [map_const_phase h]
      exact ⟨List.pairwise_replicate.mpr (Or.inr (Nat.le_refl p)), fun x hx => by rw [(List.mem_replicate.mp hx).2]; exact Nat.le_refl p⟩

    theorem ordered_step {l : List Nat} {ops : List MigrationOp} {p q : Nat} (h : OrderedUpTo l p) (hpq : p ≤ q)
        (hops : ∀ op ∈ ops, opPhase op = q) : OrderedUpTo (l ++ ops.map opPhase) q := by
      rw [map_const_phase hops]
      refine ⟨List.pairwise_append.mpr ⟨h.1, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl q)), ?_⟩, ?_⟩
      · intro x hx y hy
        rw [(List.mem_replicate.mp hy).2]
        exact Nat.le_trans (h.2 x hx) hpq
      · intro x hx
        rcases List.mem_append.mp hx with e | e
        · exact Nat.le_trans (h.2 x e) hpq
        · rw [(List.mem_replicate.mp e).2]; exact Nat.le_refl q

    theorem diffSchema_ordered (a b : Schema) (online : Bool) :
        ((diffSchema a b online).map opPhase).Pairwise (· ≤ ·) := by
      unfold diffSchema
      simp only [List.map_append]
      exact (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_step (ordered_start (phase_dropForeignKeyOps a b))
        (by decide) (phase_dropTriggerOps a b))
        (by decide) (phase_dropViewOps a b))
        (by decide) (phase_dropFunctionOps a b))
        (by decide) (phase_dropIndexOps a b online))
        (by decide) (phase_dropTableOps a b))
        (by decide) (phase_recreateEnumOps a b))
        (by decide) (phase_createSchemaOps a b))
        (by decide) (phase_createEnumOps a b))
        (by decide) (phase_createSequenceOps a b))
        (by decide) (phase_createEarlyFunctionOps a b))
        (by decide) (phase_createTableOps a b online))
        (by decide) (phase_createIndexOps a b online))
        (by decide) (phase_addForeignKeyOps a b online))
        (by decide) (phase_validateOps a b online))
        (by decide) (phase_createLateFunctionOps a b))
        (by decide) (phase_createViewOps a b))
        (by decide) (phase_createTriggerOps a b))
        (by decide) (phase_dropRemovedFunctionOps a b))
        (by decide) (phase_dropSequenceOps a b))
        (by decide) (phase_dropRemovedEnumOps a b))
        (by decide) (phase_dropSchemaOps a b)).1

    theorem planMigration_ops (a b : Schema) (online : Bool) :
        (planMigration a b online).map PlannedStep.op = diffSchema a b online := by
      simp only [planMigration, List.map_map]
      conv => rhs; rw [← List.map_id (diffSchema a b online)]
      rfl

    theorem planMigration_spec (a b : Schema) (online : Bool) :
        (planMigration a b online).map PlannedStep.op = diffSchema a b online ∧
          planMigration a b online = (diffSchema a b online).map classifyOp :=
      ⟨planMigration_ops a b online, rfl⟩

    theorem destructive_op_flagged (op : MigrationOp) (h : isDestructiveOp op = true) : (classifyOp op).hazards ≠ [] := by
      cases op <;> simp_all [isDestructiveOp, classifyOp, opHazardCodes] <;> split <;> simp

    theorem concurrent_op_nontransactional (op : MigrationOp) (h : isConcurrentOp op = true) :
        (classifyOp op).transactional = false := by
      cases op <;> simp_all [isConcurrentOp, classifyOp, opTransactional]

    theorem classifyOp_op (op : MigrationOp) : (classifyOp op).op = op := rfl

    theorem mem_insertK {α : Type} {key : α → List String} {x y : α} : ∀ {l : List α}, y ∈ insertK key x l → y = x ∨ y ∈ l
      | [], h => by simpa [insertK] using h
      | z :: zs, h => by
        unfold insertK at h
        split at h
        · simpa using h
        · rcases List.mem_cons.mp h with e | e
          · exact Or.inr (by simp [e])
          · rcases mem_insertK e with e' | e'
            · exact Or.inl e'
            · exact Or.inr (by simp [e'])

    theorem mem_normK {α : Type} {key : α → List String} {x : α} {l : List α} (h : x ∈ normK key l) : x ∈ l := by
      unfold normK at h
      suffices ∀ acc, x ∈ l.foldl (fun acc x => if (lookup key (key x) acc).isSome then acc else insertK key x acc) acc →
          x ∈ acc ∨ x ∈ l by
        rcases this [] h with e | e
        · simp at e
        · exact e
      clear h
      induction l with
      | nil => intro acc h; exact Or.inl h
      | cons y ys ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        rcases ih _ h with e | e
        · split at e
          · exact Or.inl e
          · rcases mem_insertK e with e' | e'
            · exact Or.inr (by simp [e'])
            · exact Or.inl e'
        · exact Or.inr (by simp [e])

    theorem nodupB_cons (x : String) (xs : List String) : nodupB (x :: xs) = (!xs.contains x && nodupB xs) := rfl

    theorem dedupFrom_spec : ∀ (l seen : List String),
        nodupB (dedupFrom seen l) = true ∧ ∀ y ∈ dedupFrom seen l, y ∉ seen ∧ y ∈ l
      | [], _ => ⟨rfl, by simp [dedupFrom]⟩
      | x :: xs, seen => by
        unfold dedupFrom
        split
        · obtain ⟨h1, h2⟩ := dedupFrom_spec xs seen
          exact ⟨h1, fun y hy => ⟨(h2 y hy).1, by simp [(h2 y hy).2]⟩⟩
        · rename_i hx
          obtain ⟨h1, h2⟩ := dedupFrom_spec xs (x :: seen)
          refine ⟨?_, ?_⟩
          · rw [nodupB_cons, h1, Bool.and_true, Bool.not_eq_true']
            cases hc : (dedupFrom (x :: seen) xs).contains x
            · rfl
            · have := h2 x (by simpa using hc); simp at this
          · intro y hy
            rcases List.mem_cons.mp hy with e | e
            · subst e; exact ⟨by simpa using hx, by simp⟩
            · have := h2 y e
              exact ⟨fun h => this.1 (by simp [h]), by simp [this.2]⟩

    theorem dedupFrom_nodup : ∀ (l seen : List String), nodupB l = true → (∀ y ∈ l, y ∉ seen) → dedupFrom seen l = l
      | [], _, _, _ => rfl
      | x :: xs, seen, h, hd => by
        rw [nodupB_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
        have hx : seen.contains x = false := by simpa using hd x (by simp)
        simp only [dedupFrom, hx, Bool.false_eq_true, ite_false]
        rw [dedupFrom_nodup xs (x :: seen) h.2]
        intro y hy
        simp only [List.mem_cons, not_or]
        refine ⟨fun e => ?_, hd y (by simp [hy])⟩
        subst e; simp [hy] at h

    theorem normalizeSchema_wellFormed (s : Schema) : WellFormed (normalizeSchema s) := by
      simp only [WellFormed, wellFormed, normalizeSchema, Bool.and_eq_true, List.all_eq_true, tableWellFormed]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨sortedK_iff.mpr (sorted_normK _), sortedK_iff.mpr (sorted_normK _)⟩, ?_⟩,
        sortedK_iff.mpr (sorted_normK _)⟩, ?_⟩, sortedK_iff.mpr (sorted_normK _)⟩, sortedK_iff.mpr (sorted_normK _)⟩,
        sortedK_iff.mpr (sorted_normK _)⟩, sortedK_iff.mpr (sorted_normK _)⟩, sortedK_iff.mpr (sorted_normK _)⟩
      · intro e he
        obtain ⟨e', _, rfl⟩ := List.mem_map.mp (mem_normK he)
        exact (dedupFrom_spec _ _).1
      · intro t ht
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp (mem_normK ht)
        exact ⟨sortedK_iff.mpr (sorted_normK _), sortedK_iff.mpr (sorted_normK _)⟩

    theorem normalizeSchema_of_wellFormed (s : Schema) (h : WellFormed s) : normalizeSchema s = s := by
      have hw := wf_of_wellFormed h
      have hE : s.enums.map normalizeEnum = s.enums := by
        conv => rhs; rw [← List.map_id s.enums]
        apply List.map_congr_left
        intro e he
        simp only [normalizeEnum, dedup, id]
        rw [dedupFrom_nodup _ _ (hw.values e he) (by simp)]
      have hT : s.tables.map normalizeTable = s.tables := by
        conv => rhs; rw [← List.map_id s.tables]
        apply List.map_congr_left
        intro t ht
        simp only [normalizeTable, id, normK_sorted (hw.columns t ht), normK_sorted (hw.constraints t ht)]
      obtain ⟨sc, en, sq, tb, ix, fn, vw, tr⟩ := s
      simp only at hE hT
      simp only [normalizeSchema, hE, hT, normK_sorted hw.schemas, normK_sorted hw.enums, normK_sorted hw.tables,
        normK_sorted hw.indexes, normK_sorted hw.sequences, normK_sorted hw.functions, normK_sorted hw.views,
        normK_sorted hw.triggers]

    theorem normalizeSchema_idem (s : Schema) : normalizeSchema (normalizeSchema s) = normalizeSchema s :=
      normalizeSchema_of_wellFormed _ (normalizeSchema_wellFormed s)

    theorem maxLock_rank (a b : LockLevel) : lockRank (maxLock a b) = max (lockRank a) (lockRank b) := by
      unfold maxLock; split <;> omega

    theorem maxLockLevel_rank_aux : ∀ (steps : List PlannedStep) (acc : LockLevel),
        lockRank (steps.foldl (fun acc st => maxLock acc st.lockLevel) acc) =
          steps.foldl (fun m st => max m (lockRank st.lockLevel)) (lockRank acc)
      | [], _ => rfl
      | st :: rest, acc => by
        simp only [List.foldl_cons]
        rw [maxLockLevel_rank_aux rest, maxLock_rank]

    theorem foldl_max_init (f : PlannedStep → Nat) : ∀ (l : List PlannedStep) (m : Nat),
        m ≤ l.foldl (fun m st => max m (f st)) m
      | [], _ => Nat.le_refl _
      | x :: xs, m => Nat.le_trans (Nat.le_max_left m (f x)) (foldl_max_init f xs _)

    theorem foldl_max_mem (f : PlannedStep → Nat) : ∀ (l : List PlannedStep) (m : Nat),
        ∀ st ∈ l, f st ≤ l.foldl (fun m st => max m (f st)) m
      | [], _, _, h => by simp at h
      | x :: xs, m, st, h => by
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp h with e | e
        · subst e; exact Nat.le_trans (Nat.le_max_right m (f st)) (foldl_max_init f xs _)
        · exact foldl_max_mem f xs _ st e

    theorem maxLockLevel_upper (steps : List PlannedStep) :
        ∀ st ∈ steps, lockRank st.lockLevel ≤ lockRank (maxLockLevel steps) := by
      intro st h
      unfold maxLockLevel
      rw [maxLockLevel_rank_aux]
      exact foldl_max_mem (fun st => lockRank st.lockLevel) steps _ st h

    theorem maxLockLevel_attained_aux : ∀ (steps : List PlannedStep) (acc : LockLevel),
        steps.foldl (fun acc st => maxLock acc st.lockLevel) acc = acc ∨
          ∃ st, st ∈ steps ∧ st.lockLevel = steps.foldl (fun acc st => maxLock acc st.lockLevel) acc
      | [], _ => Or.inl rfl
      | st :: rest, acc => by
        simp only [List.foldl_cons]
        rcases maxLockLevel_attained_aux rest (maxLock acc st.lockLevel) with h | ⟨st', h1, h2⟩
        · rw [h]
          unfold maxLock
          split
          · exact Or.inr ⟨st, by simp, rfl⟩
          · exact Or.inl rfl
        · exact Or.inr ⟨st', by simp [h1], h2⟩

    theorem maxLockLevel_attained (steps : List PlannedStep) (h : steps ≠ []) :
        ∃ st, st ∈ steps ∧ lockRank st.lockLevel = lockRank (maxLockLevel steps) := by
      unfold maxLockLevel
      rcases maxLockLevel_attained_aux steps .accessShare with e | ⟨st, h1, h2⟩
      · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
        refine ⟨x, by simp, ?_⟩
        rw [e]
        have := maxLockLevel_upper (x :: xs) x (by simp)
        unfold maxLockLevel at this
        rw [e] at this
        have h0 : lockRank LockLevel.accessShare = 0 := rfl
        rw [h0] at this
        rw [h0]; omega
      · exact ⟨st, h1, by rw [h2]⟩

    theorem maxLockLevel_nil : maxLockLevel [] = .accessShare := rfl

    theorem maxLockLevel_upper_all (steps : List PlannedStep) :
        (steps.all fun st => decide (lockRank st.lockLevel ≤ lockRank (maxLockLevel steps))) = true := by
      rw [List.all_eq_true]
      intro st h
      exact decide_eq_true (maxLockLevel_upper steps st h)

    theorem isDestructiveOp_iff_drop_phase (op : MigrationOp) :
        isDestructiveOp op = true ↔ (opPhase op ≤ 1 ∨ 9 ≤ opPhase op) := by
      cases op <;> simp [isDestructiveOp, opPhase]
      · rename_i c _
        cases isForeignKey c.kind <;> simp
      all_goals (rename_i x; first | cases x.afterTables <;> simp | cases x <;> simp)

    theorem diffSchema_drops_foreign_keys_first (a b : Schema) (online : Bool) :
        (diffSchema a b online).take (dropForeignKeyOps a b).length = dropForeignKeyOps a b := by
      unfold diffSchema
      simp only [List.append_assoc]
      exact List.take_left
    "#
}
