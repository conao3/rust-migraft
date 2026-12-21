import Leanassay
import LeanRustGen.Embed.migraft.h6bd13171e8498a8a.model

open Plausible model

def genOf (xs : List String) : Gen String := do
  let i ← Gen.choose Nat 0 (xs.length - 1) (by omega)
  pure (xs.getD i.val "")

def genList (most : Nat) (gen : Gen α) : Gen (List α) := do
  let n ← Gen.choose Nat 0 most (by omega)
  (List.range n.val).mapM fun _ => gen

def genBool : Gen Bool := do pure ((← Gen.choose Nat 0 1 (by omega)).val = 0)

def genOption (gen : Gen α) : Gen (Option α) := do
  if (← genBool) then pure none else pure (some (← gen))

def genSchemaName : Gen String := genOf ["public", "s"]
def genTableName : Gen String := genOf ["t", "u"]
def genColumnName : Gen String := genOf ["c", "d", "e"]

def genColumnType : Gen (String × List String) := do
  match (← Gen.choose Nat 0 3 (by omega)).val with
  | 0 => pure ("integer", [])
  | 1 => pure ("text", [])
  | 2 => pure ("e", ["public", "e"])
  | _ => pure ("s.f", ["s", "f"])

def genColumn : Gen ColumnDef := do
  let (ty, ref) ← genColumnType
  pure ⟨← genColumnName, ty, ← genBool, ← genOption (genOf ["0", "1"]), ref, ← genOption (genOf ["c + 1", "c * 2"])⟩

def genKind : Gen ConstraintKind := do
  match (← Gen.choose Nat 0 3 (by omega)).val with
  | 0 => pure (.primaryKey [← genColumnName])
  | 1 => pure (.unique (← genList 2 genColumnName))
  | 2 => pure (.foreignKey [← genColumnName] (← genSchemaName) (← genTableName) ["c"] "NO ACTION" (← genOf ["NO ACTION", "CASCADE"]))
  | _ => pure (.check (← genOf ["c > 0", "d <> 1"]))

def genConstraint : Gen ConstraintDef := do pure ⟨← genOf ["k1", "k2"], ← genKind⟩

def genTable : Gen TableDef := do
  pure ⟨← genSchemaName, ← genTableName, ← genList 3 genColumn, ← genList 2 genConstraint⟩

def genEnum : Gen EnumDef := do
  pure ⟨← genSchemaName, ← genOf ["e", "f"], ← genList 3 (genOf ["x", "y", "z"])⟩

def genIndex : Gen IndexDef := do
  pure ⟨← genSchemaName, ← genTableName, ← genOf ["i", "j"], ← genBool, ← genOf ["btree", "hash"],
    ← genList 2 (genOf ["c", "(lower(d))"]), ← genOption (genOf ["c > 0"])⟩

def genSequence : Gen SequenceDef := do
  pure ⟨← genSchemaName, ← genOf ["q", "r"], ← genOf ["CACHE 1", "CACHE 2"]⟩

def genFunction : Gen FunctionDef := do
  pure ⟨← genSchemaName, ← genOf ["f", "g"], ← genOf ["", "integer"], ← genOf ["RETURNS int", "RETURNS text"],
    ← genOf ["body1", "body2"], ← genBool⟩

def genView : Gen ViewDef := do
  pure ⟨← genOf ["0000", "0001"], ← genSchemaName, ← genOf ["v", "w"], ← genOf ["SELECT 1", "SELECT 2"]⟩

def genTrigger : Gen TriggerDef := do
  pure ⟨← genSchemaName, ← genTableName, ← genOf ["r1", "r2"], [← genSchemaName, ← genOf ["f", "g"], ""],
    ← genOf ["BEFORE INSERT", "AFTER UPDATE"]⟩

def genUnnormalizedSchema : Gen Schema := do
  pure ⟨← genList 2 genSchemaName, ← genList 2 genEnum, ← genList 2 genSequence, ← genList 3 genTable,
    ← genList 2 genIndex, ← genList 3 genFunction, ← genList 2 genView, ← genList 2 genTrigger⟩

def genSchema : Gen Schema := normalizeSchema <$> genUnnormalizedSchema

def genOp : Gen MigrationOp := do
  let s ← genSchemaName
  let t ← genTableName
  let c ← genColumnName
  match (← Gen.choose Nat 0 31 (by omega)).val with
  | 0 => pure (.createSchema s)
  | 1 => pure (.dropSchema s)
  | 2 => pure (.createEnum (← genEnum))
  | 3 => pure (.addEnumValue s (← genOf ["e", "f"]) (← genOf ["x", "y", "z"]))
  | 4 => pure (.dropEnum s (← genOf ["e", "f"]))
  | 5 => pure (.createTable (← genTable))
  | 6 => pure (.dropTable s t)
  | 7 => pure (.addColumn s t (← genColumn))
  | 8 => pure (.dropColumn s t c)
  | 9 => pure (.alterColumnType s t (← genColumn))
  | 10 => pure (.setColumnDefault s t c (← genOf ["0", "1"]))
  | 11 => pure (.dropColumnDefault s t c)
  | 12 => pure (.setColumnNotNull s t c (← genBool))
  | 13 => pure (.dropColumnNotNull s t c)
  | 14 => pure (.addConstraint s t (← genConstraint) (← genBool))
  | 15 => pure (.validateConstraint s t (← genOf ["k1", "k2"]))
  | 16 => pure (.dropConstraint s t (← genOf ["k1", "k2"]))
  | 17 => pure (.createIndex (← genIndex) (← genBool))
  | 18 => pure (.recreateEnum (← genEnum) [])
  | 19 => pure (.createSequence (← genSequence))
  | 20 => pure (.alterSequence (← genSequence))
  | 21 => pure (.dropSequence s (← genOf ["q", "r"]))
  | 22 => pure (.createFunction (← genFunction))
  | 23 => pure (.replaceFunction (← genFunction))
  | 24 => pure (.dropFunction s (← genOf ["f", "g"]) (← genOf ["", "integer"]) (← genBool))
  | 25 => pure (.createView (← genView))
  | 26 => pure (.dropViews (← genList 2 genView))
  | 27 => pure (.createTrigger (← genTrigger))
  | 28 => pure (.dropTrigger s t (← genOf ["r1", "r2"]))
  | 29 => pure (.setColumnExpression s t c (← genOf ["c + 1", "c * 2"]))
  | 30 => pure (.dropColumnExpression s t c)
  | _ => pure (.dropIndex s (← genOf ["i", "j"]) (← genBool))

instance : Inhabited Schema := ⟨⟨[], [], [], [], [], [], [], []⟩⟩
instance : Inhabited (Except String Schema) := ⟨.error ""⟩
instance : Arbitrary Schema := ⟨genSchema⟩
instance : Shrinkable Schema := ⟨fun _ => []⟩
instance : Arbitrary MigrationOp := ⟨genOp⟩
instance : Shrinkable MigrationOp := ⟨fun _ => []⟩
instance : Arbitrary (List MigrationOp) := ⟨genList 4 genOp⟩
instance : Shrinkable (List MigrationOp) := ⟨fun _ => []⟩
