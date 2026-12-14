import Swap157
namespace Sudoku173.Cross
open Counting Counting.Boost Counting.Corr Sudoku173.Improve
variable {G : Board} (h : Legal G)
noncomputable def dual (x : Cell) := ss (plan (trLegal h) x.swap)
theorem nearSwap (x y : Cell) : Near x.swap y.swap ↔ Near x y := by
  simp only [Near,box,Prod.swap,Prod.mk.injEq]
  grind
theorem perm (x : Cell) : (dual h x).cells.Perm (plan h x).cells := by
  apply permOfCover _ _ (List.nodup_cons.mp (ready h x).1).2
  · intro y m
    unfold dual
    rw [cellsS]
    apply List.mem_map.mpr
    refine ⟨y.swap,?_,rfl⟩
    rw [neighborhood,nearSwap]
    obtain ⟨n,a⟩ := (neighborhood h x y).mp m
    exact ⟨fun e => n (congrArg Prod.swap e),a⟩
  exact (swappedSide (side (trLegal h) x.swap)).ready.2.1.trans (ready h x).2.1.symm
theorem sameNaked (x : Cell) (k : Nat) :
    (plan h x).ok .naked k = (dual h x).ok .naked k := by
  funext r
  unfold dual
  rw [ssOK]
  apply Bool.eq_iff_iff.mpr
  rw [nakedIff,nakedIff]
  constructor
  · intro h' v ne
    obtain ⟨y,n,a,b⟩ := h' v ne
    exact ⟨y.swap,(nearSwap _ _).mpr n,a,b⟩
  intro h' v ne
  obtain ⟨y,n,a,b⟩ := h' v ne
  exact ⟨y.swap,(nearSwap x y.swap).mp n,a,b⟩
theorem linked (x : Cell) : Linked (plan h x) (dual h x) x := by
  refine ⟨side h x,swappedSide (side (trLegal h) x.swap),perm h x,sameNaked h x,?_,?_,?_⟩
  · intro y m a
    unfold dual at a
    rw [rowsS] at a
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp a
    have u := rowInfo h _ _ m
    have e := (rowInfo (trLegal h) _ _ mz).1
    exact u.2 (congrArg G (Prod.ext u.1 e))
  · intro y m a
    unfold dual at m
    rw [rowsS] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact (rowInfo (trLegal h) _ _ mz).2 (mateInfo h _ _ a)
  intro y m a
  unfold dual at a
  rw [matesS] at a
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp a
  exact (rowInfo h _ _ m).2 (mateInfo (trLegal h) _ _ mz)

theorem deduce157 (K : Board) (hk : Legal K) (a : Rank Cell) (x : Cell)
    (ok : (plan h x).ok .naked (a x+1) a = true ∨
      ((plan h x).ok .hidden (a x+1) a || (dual h x).ok .hidden (a x+1) a) = true)
    (known : ∀ y, a x < a y → K y = G y) : K x = G x := by
  rw [Bool.or_eq_true] at ok
  rcases ok with n|n|n
  · exact deduce163 h K hk a x (.inl n) known
  · exact deduce163 h K hk a x (.inr n) known
  unfold dual at n
  rw [ssOK] at n
  exact deduce163 (trLegal h) (trans K) (trLegal hk) (sr a) x.swap (.inr n)
    (fun y e => known y.swap e)
end Sudoku173.Cross
namespace Sudoku173
open Cross
set_option maxRecDepth 4096 in
theorem upper157 (G : Board) (valid : Legal G) :
    ∃ H : List Cell, H.length ≤ 157 ∧ ∀ K, Legal K → (∀ x ∈ H, K x = G x) → K = G :=
  Counting.Corr.defining allCells (by decide) every (Improve.plan valid) (dual valid)
    (linked valid) G Legal (deduce157 valid)
#print axioms upper157
end Sudoku173
