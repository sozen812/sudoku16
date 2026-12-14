import Tags154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
abbrev b (x : Cell) := x.1.2
abbrev d (x : Cell) := x.2.2
def place (x : Cell) (p : Q) : Cell := ((x.1.1,p.1),(x.2.1,p.2))
theorem placeInj (x : Cell) {p q : Q} (e : place x p = place x q) : p = q := by
  simp [place] at e; exact Prod.ext e.1 e.2
theorem inside (x : Cell) {p : Q} (m : p ∈ interior (b x) (d x)) : place x p ∈ peers x := by
  exact peer.mpr ⟨rfl, fun e => (bne_iff_ne.mp (List.mem_filter.mp m).2) (placeInj x (q := (b x,d x)) e)⟩
theorem otherKey {x : Cell} {l : Label} (m : l ∈ keys (b x) (d x)) :
    if l.1 then l.2 ≠ b x else l.2 ≠ d x := by
  rcases l with ⟨_|_,i⟩ <;> simp [keys,mem3] at m ⊢ <;> exact m
variable {G : Board} (h : Legal G)
noncomputable def marker (x : Cell) (l : Label) : Cell :=
  if l.1 then Classical.choose (h.row.find ((x.1.1,l.2),x.2) (G x))
  else Classical.choose (h.col.find (x.1,(x.2.1,l.2)) (G x))
theorem rowMark (x : Cell) (i : I) :
    (marker h x (true,i)).1 = (x.1.1,i) ∧ G (marker h x (true,i)) = G x :=
  Classical.choose_spec (h.row.find ((x.1.1,i),x.2) (G x))
theorem colMark (x : Cell) (i : I) :
    (marker h x (false,i)).2 = (x.2.1,i) ∧ G (marker h x (false,i)) = G x :=
  Classical.choose_spec (h.col.find (x.1,(x.2.1,i)) (G x))
theorem markVal (x : Cell) (l : Label) : G (marker h x l) = G x := by
  rcases l with ⟨_|_,i⟩
  · exact (colMark h x i).2
  · exact (rowMark h x i).2
theorem markNe {x : Cell} {l : Label} (m : l ∈ keys (b x) (d x)) : marker h x l ≠ x := by
  have e := otherKey m
  intro u
  rcases l with ⟨_|_,i⟩
  · have q := (colMark h x i).1
    rw [u] at q
    exact e (congrArg Prod.snd q.symm)
  · have q := (rowMark h x i).1
    rw [u] at q
    exact e (congrArg Prod.snd q.symm)
theorem markOut {x : Cell} {l : Label} (m : l ∈ keys (b x) (d x)) :
    box (marker h x l) ≠ box x := fun e => markNe h m (h.blk.unique _ _ e (markVal h x l))
theorem markInj {x : Cell} {l j : Label} (m : l ∈ keys (b x) (d x)) (n : j ∈ keys (b x) (d x))
    (e : marker h x l = marker h x j) : l = j := by
  rcases l with ⟨_|_,i⟩ <;> rcases j with ⟨_|_,k⟩
  · have p := (colMark h x i).1
    rw [e,(colMark h x k).1] at p
    simp_all
  · apply False.elim
    apply markOut h m
    exact Prod.ext (by rw [box,e,(rowMark h x k).1]; rfl) (by rw [box,(colMark h x i).1]; rfl)
  · apply False.elim
    apply markOut h m
    exact Prod.ext (by rw [box,(rowMark h x i).1]; rfl) (by rw [box,e,(colMark h x k).1]; rfl)
  · have p := (rowMark h x i).1
    rw [e,(rowMark h x k).1] at p
    simp_all
theorem markCell {x : Cell} {l : Label} (m : l ∈ keys (b x) (d x)) :
    marker h x l ∈ (plan h x).cells := (neighborhood h _ _).mpr ⟨markNe h m,.inr (markVal h x l)⟩
end Sudoku173.Bonus
