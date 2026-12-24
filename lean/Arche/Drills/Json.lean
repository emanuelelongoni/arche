set_option autoImplicit false

/-!
Printing of the rows of a generated drill family as JSON, for `library/drills/banks/`. Nothing here
is proved: the certificates speak of the data of a row, and a second program reads the printed text.
-/

namespace Arche.Drills.Json

/-- A JSON string, with quotation marks, backslashes and line breaks escaped. -/
def quote (s : String) : String :=
  s.foldl (fun acc c =>
    acc ++ (if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n"
      else c.toString)) "\"" ++ "\""

/-- A JSON array of values that are already printed. -/
def array (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

/-- A JSON object, from names and values that are already printed. -/
def object (l : List (String × String)) : String :=
  "{" ++ ", ".intercalate (l.map fun p => quote p.1 ++ ": " ++ p.2) ++ "}"

/-- Elements separated by commas, as they stand between the braces of a set. -/
def elements {α : Type} [ToString α] (l : List α) : String :=
  ", ".intercalate (l.map toString)

/-- An array of numbers. -/
def numbers {α : Type} [ToString α] (l : List α) : String := array (l.map toString)

/-- The object of one row. -/
def rowObject (case world : String) (variant : Option String) (slots : List (String × String))
    (options : Option (List String)) (answer : String) : String :=
  object ([("case", quote case), ("world", quote world)]
    ++ (match variant with | some v => [("variant", quote v)] | none => [])
    ++ [("slots", object (slots.map fun p => (p.1, quote p.2)))]
    ++ (match options with | some o => [("options", array (o.map quote))] | none => [])
    ++ [("answer", answer)])

/-- One JSON array, with one object on each line. -/
def printRows (l : List String) : IO Unit := do
  IO.println "["
  IO.println (",\n".intercalate l)
  IO.println "]"

end Arche.Drills.Json
