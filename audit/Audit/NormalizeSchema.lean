import Audit.Generators

open Plausible model

local instance : Arbitrary Schema := ⟨genUnnormalizedSchema⟩

set_option assay.maxSize 10
set_option assay.timeout 60000

#assay normalizeSchema using normalizeSchema_wellFormed normalizeSchema_of_wellFormed
