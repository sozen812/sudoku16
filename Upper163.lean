import Ready163
namespace Sudoku173.Improve
open Counting Counting.Boost
variable {G : Board} (h : Legal G)
theorem nakedChunk (p : Chunk Cell) (a : Rank Cell) (k : Nat) :
    p.ok .naked k a = test p.items .naked k a := by
  simp [Chunk.ok,tailTest,Chunk.items,test]
theorem naked (x : Cell) (a : Rank Cell) (k : Nat)
    (e : (plan h x).ok .naked k a) : test (groups h x) .naked k a := by
  unfold test
  rw [← (planPerm h x).all_eq]
  simpa only [items,List.all_append,Scheme.ok,nakedChunk,test] using e

def safe (G : Board) (x : Cell) (a : Rank Cell) (k : Nat) (g : Group Cell) :=
  g.ok .hidden k a = true ∨ ∃ z, box z = box g.row ∧ G z = G x ∧ k ≤ a z

theorem hiddenChunk (x : Cell) (w : I) (a : Rank Cell) (k : Nat)
    (e : (chunk h x w).ok .hidden k a) :
    ∀ g ∈ (chunk h x w).items, safe G x a k g := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp e
  intro g m
  rcases List.mem_cons.mp m with rfl|m'
  · exact Or.inl head
  unfold tailTest at tail
  split at tail
  · rename_i yes
    rw [mateAnchor] at yes
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mj
    have z := anchorSpec h x w
    refine Or.inr ⟨_,?_,z.2,of_decide_eq_true yes⟩
    change box (anchor h x w) = box (R h x (point h x (w,i)))
    rw [rowPoint]
    exact z.1
  · exact Or.inl (List.all_eq_true.mp tail _ m')

theorem hidden (x : Cell) (a : Rank Cell) (k : Nat)
    (e : (plan h x).ok .hidden k a) :
    ∀ g ∈ groups h x, safe G x a k g := by
  simp only [Scheme.ok,Bool.and_eq_true] at e
  intro g mg
  have m := (planPerm h x).mem_iff.mpr mg
  simp only [items,List.mem_append] at m
  rcases m with b|p|q|r
  · exact Or.inl (List.all_eq_true.mp e.1 _ b)
  · exact hiddenChunk h x (w1 x.2.1) a k e.2.1 g p
  · exact hiddenChunk h x (w2 x.2.1) a k e.2.2.1 g q
  · exact hiddenChunk h x (w3 x.2.1) a k e.2.2.2 g r

theorem deduce163 (K : Board) (hk : Legal K) (a : Rank Cell) (x : Cell)
    (ok : (plan h x).ok .naked (a x+1) a = true ∨ (plan h x).ok .hidden (a x+1) a = true)
    (known : ∀ y, a x < a y → K y = G y) : K x = G x := by
  rcases ok with n|n
  · exact deduce h K hk a x (Or.inl (naked h x a _ n)) known
  obtain ⟨y,yr,yv⟩ := hk.row.find x (G x)
  by_cases ey : G y = G x
  · exact (congrArg K (h.row.unique y x yr ey).symm).trans yv
  obtain ⟨p,hp,ep⟩ := selectPeer h x (G y) ey
  have t := hidden h x a _ n _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have r := rs h x p
  have ry := h.row.unique (R h x p) y (r.1.trans yr.symm) (r.2.trans ep)
  have z := zs h x p
  exfalso
  rcases t with t|⟨b,bx,bv,highB⟩
  · simp only [group,Group.ok,pass,Bool.or_eq_true] at t
    rcases t with hr|hz
    · rw [ry] at hr
      exact ey ((known y (of_decide_eq_true hr)).symm.trans yv)
    · have eq := hk.col.unique (Z h x p) y (z.1.trans (congrArg Prod.snd ry))
        ((known _ (of_decide_eq_true hz)).trans (z.2.trans yv.symm))
      exact ey ((congrArg G eq.symm).trans z.2)
  · change box b = box (R h x p) at bx
    rw [ry] at bx
    have eq := hk.blk.unique b y bx ((known b highB).trans (bv.trans yv.symm))
    exact ey ((congrArg G eq.symm).trans bv)
end Sudoku173.Improve

namespace Sudoku173
open Improve
set_option maxRecDepth 4096 in
theorem upper163 (G : Board) (valid : Legal G) :
    ∃ H : List Cell, H.length ≤ 163 ∧ ∀ K, Legal K → (∀ x ∈ H, K x = G x) → K = G :=
  Counting.Boost.defining allCells (by decide) every (plan valid) (ready valid) G Legal (deduce163 valid)
#print axioms upper163
end Sudoku173
