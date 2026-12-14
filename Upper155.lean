import Upper157
import Restore155
namespace Sudoku173.Cross
open Counting Counting.Boost Counting.Corr Sudoku173.Improve
variable {G : Board} (h : Legal G)
theorem baseND {s : Scheme Cell} {x : Cell} (a : Side s x) : (mates s.base).Nodup := by
  have e := (List.nodup_append.mp a.nd).2.1
  unfold mates flat at e
  rw [List.map_append] at e
  exact (List.nodup_append.mp e).1
theorem baseSpec (x y : Cell) (m : y ∈ mates (plan h x).base) :
    y.2.1 = x.2.1 ∧ G y = G x ∧ y ≠ x := by
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mg
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mj
  have e := zs h x (point h x (x.2.1,i))
  rw [rowPoint] at e
  have nc := (mem3 _ _).mp mi
  have fst := congrArg Prod.fst e.1
  refine ⟨fst,e.2,?_⟩
  intro q
  change Z h x (point h x (x.2.1,i)) = x at q
  rw [q] at e
  exact nc (congrArg Prod.snd e.1.symm)

theorem anchorMem (x y : Cell) (a : y.1.1 = x.1.1) (b : G y = G x) (ne : y ≠ x) :
    y ∈ anchors (plan h x) := by
  have diff : y.2.1 ≠ x.2.1 := fun e => ne (h.blk.unique _ _ (Prod.ext a e) b)
  have eq := anchorSpec h x y.2.1
  have t : y = anchor h x y.2.1 := h.blk.unique _ _
    ((show box y = (x.1.1,y.2.1) from Prod.ext a rfl).trans eq.1.symm) (b.trans eq.2.symm)
  have choices : ∀ i j : I, i ≠ j → i = w1 j ∨ i = w2 j ∨ i = w3 j := by decide
  simp only [anchors,plan,mateAnchor,List.mem_cons,List.not_mem_nil,or_false]
  rcases choices _ _ diff with q|q|q <;> rw [q] at t <;> first | exact .inl t | exact .inr (.inl t) | exact .inr (.inr t)

theorem matched (x : Cell) : Matched (plan h x) (dual h x) x := by
  have link := linked h x
  refine ⟨link,?_,?_⟩
  · apply permOfCover _ _ (baseND link.snd)
    · intro y m
      change y ∈ mates ((plan (trLegal h) x.swap).base.map sg) at m
      have e : mates ((plan (trLegal h) x.swap).base.map sg) =
          (mates (plan (trLegal h) x.swap).base).map Prod.swap := by
        simp only [mates,List.map_map]; rfl
      rw [e] at m
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      obtain ⟨a,b,c⟩ := baseSpec (trLegal h) x.swap z mz
      exact anchorMem h x z.swap a b (fun t => c (congrArg Prod.swap t))
    simp [anchors,mates,link.snd.base]
  · apply permOfCover _ _ (baseND link.fst)
    · intro y m
      obtain ⟨a,b,c⟩ := baseSpec h x y m
      have q := anchorMem (trLegal h) x.swap y.swap a b (fun t => c (congrArg Prod.swap t))
      have e : anchors (dual h x) = (anchors (plan (trLegal h) x.swap)).map Prod.swap := rfl
      rw [e]
      exact List.mem_map.mpr ⟨_,q,rfl⟩
    simp [anchors,mates,link.fst.base]
end Sudoku173.Cross
namespace Sudoku173
open Cross
set_option maxRecDepth 4096 in
theorem upper155 (G : Board) (valid : Legal G) :
    ∃ H : List Cell, H.length ≤ 155 ∧ ∀ K, Legal K → (∀ x ∈ H, K x = G x) → K = G :=
  Counting.Corr.definingW allCells (by decide) every (Improve.plan valid) (dual valid)
    (matched valid) G Legal (deduce157 valid)
#print axioms upper155
end Sudoku173
