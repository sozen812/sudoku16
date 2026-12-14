import Recipe154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
variable {G : Board} (h : Legal G)
theorem forceBlock (K : Board) (hk : Legal K) (a : Rank Cell) (x : Cell) (t : Tag)
    (full : pin (a x+1) true (upper h x t) a)
    (known : ∀ y, a x < a y → K y = G y) : K x = G x := by
  have fixed (y : Cell) (m : y ∈ upper h x t) : K y = G y :=
    known y (of_decide_eq_true (beq_iff_eq.mp ((List.all_eq_true.mp full) y m)))
  have atKey (l : Label) (m : l ∈ hot (b x) (d x) t) : K (marker h x l) = G x :=
    (fixed _ (List.mem_append.mpr (.inl (List.mem_map_of_mem m)))).trans (markVal h x l)
  obtain ⟨y,eq,val⟩ := hk.blk.find x (G x)
  by_cases same : y = x
  · exact same ▸ val
  have n : G y ≠ G x := diff h (peer.mpr ⟨eq,same⟩)
  have er := congrArg Prod.fst eq.symm
  have ec := congrArg Prod.snd eq.symm
  have rowNo : (true,y.1.2) ∉ hot (b x) (d x) t := by
    intro m
    have q := (rowMark h x y.1.2).1
    have z : marker h x (true,y.1.2) = y := hk.row.unique _ _
      (q.trans (Prod.ext er rfl)) ((atKey _ m).trans val.symm)
    exact n (z ▸ markVal h x (true,y.1.2))
  have colNo : (false,y.2.2) ∉ hot (b x) (d x) t := by
    intro m
    have q := (colMark h x y.2.2).1
    have z : marker h x (false,y.2.2) = y := hk.col.unique _ _
      (q.trans (Prod.ext ec rfl)) ((atKey _ m).trans val.symm)
    exact n (z ▸ markVal h x (false,y.2.2))
  let p : Q := (y.1.2,y.2.2)
  have q : place x p = y :=
    Prod.ext (Prod.ext er rfl) (Prod.ext ec rfl)
  have m : p ∈ core (b x) (d x) t := by
    have mem : ∀ v : Q, v ∈ coords := by rintro ⟨i,j⟩; revert i j; decide
    have ne : p ≠ (b x,d x) := fun z => same (q.symm.trans (congrArg (place x) z))
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem _,bne_iff_ne.mpr ne⟩,
      by simp [must,p,rowNo,colNo]⟩
  have u := fixed y (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,m,q⟩)))
  exact False.elim (n (u.symm.trans val))

noncomputable def score (x : Cell) (a : Rank Cell) :=
  if a x < 512 then
    if triple (plan h x) (dual h x) (a x+1) a == 1 ||
      tags.any (fun t => pin (a x+1) true (upper h x t) a) then 1 else 0
  else 0
theorem scoreOne (x : Cell) (a : Rank Cell) : score h x a ≤ 1 := by
  unfold score; split <;> try split
  all_goals decide

theorem solve (K : Board) (hk : Legal K) (a : Rank Cell) (x : Cell)
    (pos : score h x a ≠ 0) : a x < 512 ∧ ((∀ y, a x < a y → K y = G y) → K x = G x) := by
  unfold score at pos
  split at pos
  · refine ⟨by assumption,?_⟩
    intro known
    split at pos
    · rename_i e
      rcases (Bool.or_eq_true ..).mp e with left|right
      · apply deduce157 h K hk a x _ known
        simp only [triple,bit,join,beq_iff_eq,Bool.toNat_eq_one,Bool.or_eq_true] at left ⊢
        exact left
      obtain ⟨t,_,m⟩ := List.any_eq_true.mp right
      exact forceBlock h K hk a x t m known
    · contradiction
  · contradiction
end Sudoku173.Bonus
