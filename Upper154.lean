import Block154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
variable {G : Board} (h : Legal G)
theorem improved (x : Cell) : Improved (plan h x) (dual h x) x (score h x) := by
  let s := plan h x
  let t := dual h x
  have link := matched h x
  have nx := (List.nodup_cons.mp link.fst.ready.1).1
  have nt := (List.nodup_cons.mp link.snd.ready.1).1
  intro i hi r
  apply extraMass 512 (i+1) (by decide) hi link.fst.ready.2.1 tags (recipe h x) degree
    (fun tag _ => valid h x tag) (exclusive h x (i+1)) (bonusTags _ _)
  · intro a
    have stable {b c d : Kind} (z : Scheme Cell) (q : x ∉ z.cells)
        (f : z.Fits b c d) (mode : Mode) :
        z.ok mode (i+1) (put a x i) = z.ok mode (i+1) a :=
      (schemeCounted 512 _ hi mode f).stable x q a i
    obtain ⟨b,c,d,f⟩ := link.fst.ready.2.2
    obtain ⟨b',c',d',f'⟩ := link.snd.ready.2.2
    simp only [score,same,hi,↓reduceIte,triple,bit,join,stable _ nx f,stable _ nt f']
    cases (plan h x).ok .naked (i+1) a <;> cases (plan h x).ok .hidden (i+1) a <;>
      cases (dual h x).ok .hidden (i+1) a <;> simp
  · intro tag _ a e
    have q : pin (i+1) true (upper h x tag) (put a x i) := by
      apply List.all_eq_true.mpr
      intro y hy
      have ne : y ≠ x := fun eq => nx (eq ▸ upperSub h x tag hy)
      simpa only [beq_iff_eq,high,put,ne,↓reduceIte] using pinTrue h e hy
    have any : tags.any (fun j => pin (i+1) true (upper h x j) (put a x i)) := by
      apply List.any_eq_true.mpr
      exact ⟨tag,by assumption,q⟩
    rw [excludes h e]
    simp [score,same,hi,any]
end Sudoku173.Bonus
namespace Sudoku173
open Cross Bonus
set_option maxRecDepth 4096 in
theorem upper154 (G : Board) (valid : Legal G) :
    ∃ H : List Cell, H.length ≤ 154 ∧ ∀ K, Legal K → (∀ x ∈ H, K x = G x) → K = G :=
  Counting.Corr.defining154 allCells (by decide) every (Improve.plan valid) (dual valid)
    (matched valid) (score valid) (improved valid) (scoreOne valid) G Legal (solve valid)
#print axioms upper154
end Sudoku173
