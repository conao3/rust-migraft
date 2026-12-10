import Audit.Generators

open model

set_option assay.maxSize 10
set_option assay.timeout 60000

#assay diffSchema using applyPlan_diffSchema diffSchema_self_empty diffSchema_ordered diffSchema_drops_foreign_keys_first
