import Threshold
namespace Counting
variable {α : Type} [DecidableEq α]
structure Group (α : Type) where
  row : α
  col : α
  box : Option α
  mate : α

def Group.cells (g : Group α) : List α :=
  [g.row,g.col] ++ g.box.toList ++ [g.mate]
def high (k : Nat) (r : Rank α) (x : α) := decide (k ≤ r x)
def Group.ok (g : Group α) (mode : Mode) (k : Nat) (r : Rank α) :=
  pass mode (high k r g.row) (high k r g.col)
    (g.box.any (high k r)) (high k r g.mate)
def Group.ways (g : Group α) (m k : Nat) (mode : Mode) :=
  if g.box.isSome then long m k mode else short m k mode

theorem groupCount (m k : Nat) (hk : k ≤ m) (mode : Mode)
    (g : Group α) (nd : g.cells.Nodup) (r : Rank α) :
    mass m g.cells (fun a => (g.ok mode k a).toNat) r = g.ways m k mode := by
  rcases g with ⟨x,y,_|b,z⟩
  · simp [Group.cells] at nd
    obtain ⟨⟨xy,xz⟩,yz⟩ := nd
    simp only [Group.cells,Group.ok,Group.ways,Option.toList,List.append_nil,
      List.cons_append,List.nil_append,step,zeroMass,high,Option.any,
      other _ xy,other _ xz,other _ yz,same]
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, short, ← branchSum m k hk]
  · simp [Group.cells] at nd
    obtain ⟨⟨xy,xb,xz⟩,⟨yb,yz⟩,bz⟩ := nd
    simp only [Group.cells,Group.ok,Group.ways,Option.toList,
      List.cons_append,List.nil_append,step,zeroMass,high,Option.any,
      other _ xy,other _ xz,other _ yz,other _ xb,other _ yb,other _ bz,same]
    simp only [Option.isSome, ↓reduceIte, long, ← branchSum m k hk]
