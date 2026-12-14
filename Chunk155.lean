import Head155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
omit [DecidableEq α] in
theorem oneW (k : Nat) (gs : List α) (t : Rank α) : productW gs k 1 1 t = 1 := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
    change weight k 1 1 x t * productW xs k 1 1 t = 1
    simp [weight,ih]
theorem tailPair (m k : Nat) (hk : k ≤ m) (gs : List (Group α)) (len : gs.length = 3) (flag : Bool) :
    PairCount m (rows gs) (gs.flatMap Group.cells)
      (fun t => (tailTest gs .hidden k flag t).toNat)
      (fun t => (tailTest gs .both k flag t).toNat)
      (if flag then tailWays m k .both true (ns gs) (nl gs) * m^3
       else twin m k 1 1 false ^ ns gs * twin m k 1 1 true ^ nl gs) := by
  have h := groupMany m k 1 1 hk gs
  simp only [oneW,Nat.one_mul] at h
  cases flag
  · exact h
  refine ⟨h.sub,fun _ _ _ _ => rfl,?_,?_⟩
  · intro x hx t i
    exact congrArg Bool.toNat ((baseCounted m k hk .naked gs).stable x hx t i)
  intro nd r
  have c : (fun t => (tailTest gs .hidden k true t).toNat) = fun _ => 1 := rfl
  rw [c]
  simp only [massConst,rows,List.length_map,len,Nat.mul_one,massScale,tailCount m k hk _ _ gs nd,
    ↓reduceIte]
  exact Nat.mul_comm _ _

theorem chunkPair (m k a b : Nat) (hk : k ≤ m) (p : Chunk α) (len : p.rest.length = 3)
    {x : Kind} (fit : p.fits x) :
    PairCount m (rows p.items) p.cells
      (fun t => weight k a b p.first.mate t * (p.ok .hidden k t).toNat)
      (fun t => weight k a b p.first.mate t * (p.ok .both k t).toNat)
      (twinPart m k a b x) := by
  have piece (flag) := (headPair m k a b hk p.first flag).mul (tailPair m k hk p.rest len flag)
  have z : p.first.mate ∈ p.first.cells := by simp [Group.cells]
  have ne : (p.first.cells ++ p.rest.flatMap Group.cells).Nodup →
      p.first.mate ∉ [p.first.row] ++ rows p.rest := by
    intro nd
    obtain ⟨h,_,d⟩ := List.nodup_append.mp nd
    have hs := (groupMany m k 1 1 hk p.rest).sub
    have e : p.first.mate ∉ rows p.rest := fun he => d _ z _ (hs he) rfl
    simp [Group.cells] at h
    simp [Ne.symm h.1.2.2,e]
  have h := (piece true).choose (piece false) k p.first.mate (List.mem_append.mpr (.inl z)) ne
    (by intro t e; simp [gHead,headTest,localPass,e])
    (by intro t e; simp [gHead,headTest,localPass,e])
  simp only [nHead,fit.1,fit.2.1,fit.2.2,↓reduceIte,Bool.false_eq_true] at h
  have f : (fun t => weight k a b p.first.mate t * (p.ok .hidden k t).toNat) =
      fun t => if high k t p.first.mate then
        fHead k a b p.first true t * (tailTest p.rest .hidden k true t).toNat
        else fHead k a b p.first false t * (tailTest p.rest .hidden k false t).toNat := by
    funext t
    unfold weight Chunk.ok Group.ok fHead pass
    cases high k t p.first.mate <;> simp [andMul,Nat.mul_assoc]
  have g : (fun t => weight k a b p.first.mate t * (p.ok .both k t).toNat) =
      fun t => gHead k a b p.first true t * (tailTest p.rest .both k true t).toNat +
        gHead k a b p.first false t * (tailTest p.rest .both k false t).toNat := by
    funext t
    unfold weight Chunk.ok Group.ok gHead headTest localPass
    cases high k t p.first.mate <;> simp [andMul,Nat.mul_assoc]
  rw [f,g]
  exact h
end Counting.Corr
