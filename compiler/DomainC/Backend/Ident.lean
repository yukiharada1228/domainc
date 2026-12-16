/-!
# Identifier policy for emitted code

Identifiers are restricted to ASCII `[A-Za-z][A-Za-z0-9]*` so no escaping
is needed in TypeScript string literals or Mermaid node IDs. Unicode and
reserved words are rejected rather than mangled.
-/
namespace DomainC.Backend

def tsReserved : List String :=
  ["break","case","catch","class","const","continue","debugger","default","delete",
   "do","else","enum","export","extends","false","finally","for","function","if",
   "import","in","instanceof","new","null","return","super","switch","this","throw",
   "true","try","typeof","var","void","while","with","as","implements","interface",
   "let","package","private","protected","public","static","yield","any","boolean",
   "constructor","declare","get","module","require","number","set","string","symbol",
   "type","from","of","bigint","never","unknown","undefined","object","readonly",
   "keyof","infer","is","asserts","await","async","abstract","namespace","satisfies",
   "arguments","eval","Result","Object","Array","Error"]

/-- Mermaid stateDiagram keywords that must not be used as node IDs. -/
def mermaidReserved : List String :=
  ["end","state","note","direction","classDef","class","style","click","as","left","right","of"]

def isAsciiIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && c.toNat < 128 && cs.all (fun d => (d.isAlpha || d.isDigit) && d.toNat < 128)

def checkIdent (what : String) (s : String) (extraReserved : List String := []) : Except String Unit := do
  unless isAsciiIdent s do throw s!"{what} '{s}' is not an ASCII identifier [A-Za-z][A-Za-z0-9]*"
  if tsReserved.contains s || extraReserved.contains s then
    throw s!"{what} '{s}' is a reserved word"

def checkDistinct (what : String) : List String → Except String Unit
  | [] => pure ()
  | x :: xs => if xs.contains x then throw s!"duplicate {what} '{x}'" else checkDistinct what xs

end DomainC.Backend
