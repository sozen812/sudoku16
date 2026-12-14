import Restore
namespace Sudoku173
open Counting
abbrev I := Fin 4
abbrev Q := I × I
abbrev Cell := Q × Q
abbrev Board := Cell → Q
def box (x : Cell) : Q := (x.1.1,x.2.1)
structure UnitOK (G : Board) (u : Cell → Q) : Prop where
  find : ∀ x v, ∃ y, u y = u x ∧ G y = v
  unique : ∀ x y, u x = u y → G x = G y → x = y
structure Legal (G : Board) : Prop where
  row : UnitOK G Prod.fst
  col : UnitOK G Prod.snd
  blk : UnitOK G box

def coords : List Q := [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3)]
def allCells := coords.flatMap fun i => coords.map fun j => (i,j)
theorem every (x : Cell) : x ∈ allCells := by
  have e (p : Q) : p ∈ coords := by rcases p with ⟨i,j⟩; revert i j; decide
  exact List.mem_flatMap.mpr ⟨x.1,e _,List.mem_map.mpr ⟨x.2,e _,rfl⟩⟩

def peers (x : Cell) : List Cell :=
  (coords.map fun p => ((x.1.1,p.1),(x.2.1,p.2))).filter (fun y => y != x)
def extra (x p : Cell) : Option Cell :=
  if x.1 = p.1 ∨ x.2 = p.2 then none else some p

theorem peer {x p : Cell} : p ∈ peers x ↔ box p = box x ∧ p ≠ x := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases p with ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp only [peers,List.mem_filter,List.mem_map,bne_iff_ne,box,Prod.mk.injEq]
  have mem : (f,h) ∈ coords := by revert f h; decide
  grind

set_option maxHeartbeats 4000000 in
theorem layout (x : Cell) : (peers x).Nodup ∧
    (peers x).countP (fun p => (extra x p).isNone) = 6 ∧
    (peers x).countP (fun p => (extra x p).isSome) = 9 := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  revert a b c d
  decide +kernel

variable {G : Board} (h : Legal G)
noncomputable def R (x p : Cell) := Classical.choose (h.row.find x (G p))
noncomputable def C (x p : Cell) := Classical.choose (h.col.find x (G p))
noncomputable def Z (x p : Cell) := Classical.choose (h.col.find (R h x p) (G x))
noncomputable def group (x p : Cell) : Group Cell := ⟨R h x p,C h x p,extra x p,Z h x p⟩
noncomputable def groups (x : Cell) := (peers x).map (group h x)

theorem rs (x p : Cell) : (R h x p).1 = x.1 ∧ G (R h x p) = G p :=
  Classical.choose_spec (h.row.find x (G p))
theorem cs (x p : Cell) : (C h x p).2 = x.2 ∧ G (C h x p) = G p :=
  Classical.choose_spec (h.col.find x (G p))
theorem zs (x p : Cell) : (Z h x p).2 = (R h x p).2 ∧ G (Z h x p) = G x :=
  Classical.choose_spec (h.col.find (R h x p) (G x))
theorem counts (x : Cell) : ns (groups h x) = 6 ∧ nl (groups h x) = 9 := by
  unfold ns nl groups
  rw [List.countP_map,List.countP_map]
  exact (layout x).2
