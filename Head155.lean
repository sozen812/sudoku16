import Pair155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def fHead (k a b : Nat) (g : Group α) (flag : Bool) (r : Rank α) :=
  if flag then b else a * (high k r g.row).toNat
def gHead (k a b : Nat) (g : Group α) (flag : Bool) (r : Rank α) :=
  (if flag then b else a) * (headTest g .both k flag r).toNat
def nHead (m k a b : Nat) (g : Group α) (flag : Bool) :=
  headWays m k .both flag g.box.isSome *
    (if flag then m*(b*b) else (m-k)*(a*a))
theorem headPair (m k a b : Nat) (hk : k ≤ m) (g : Group α) (flag : Bool) :
    PairCount m [g.row] g.cells (fHead k a b g flag) (gHead k a b g flag)
      (nHead m k a b g flag) := by
  constructor
  · simp [Group.cells]
  · intro x hx t i
    have e : g.row ≠ x := fun e => hx (by simp [Group.cells,e])
    simp [fHead,high,put,e]
  · intro x hx t i
    unfold gHead
    rw [headInv _ _ _ _ _ hx]
  intro nd r
  have h (t : Rank α) : mass m [g.row] (fHead k a b g flag) t =
      if flag then m*b else a*(m-k) := by
    cases flag
    · simp only [fHead,Bool.false_eq_true,↓reduceIte,step,zeroMass,high,same]
      rw [scale,branchSum m k hk Bool.toNat]
      simp [branch]
    · change mass m [g.row] (fun _ => b) t = m*b
      simp [massConst]
  simp only [h,gHead,massScale,headCount m k hk _ _ g nd,nHead]
  cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ac_rfl

theorem groupPair (m k a b : Nat) (hk : k ≤ m) (g : Group α) :
    PairCount m [g.row] g.cells
      (fun t => weight k a b g.mate t * (g.ok .hidden k t).toNat)
      (fun t => weight k a b g.mate t * (g.ok .both k t).toNat)
      (twin m k a b g.box.isSome) := by
  have z : g.mate ∈ g.cells := by simp [Group.cells]
  have h := (headPair m k a b hk g true).choose (headPair m k a b hk g false) k g.mate z
    (by intro nd; simp [Group.cells] at nd; simp [Ne.symm nd.1.2.2])
    (by intro t e; simp [gHead,headTest,localPass,e])
    (by intro t e; simp [gHead,headTest,localPass,e])
  have f : (fun t => weight k a b g.mate t * (g.ok .hidden k t).toNat) =
      fun t => if high k t g.mate then fHead k a b g true t else fHead k a b g false t := by
    funext t
    unfold weight Group.ok fHead pass
    cases high k t g.mate <;> simp
  have p : (fun t => weight k a b g.mate t * (g.ok .both k t).toNat) =
      fun t => gHead k a b g true t + gHead k a b g false t := by
    funext t
    unfold weight Group.ok gHead headTest localPass
    cases high k t g.mate <;> simp
  rw [f,p]
  exact h

theorem groupMany (m k a b : Nat) (hk : k ≤ m) (gs : List (Group α)) :
    PairCount m (rows gs) (gs.flatMap Group.cells)
      (fun t => productW (mates gs) k a b t * (test gs .hidden k t).toNat)
      (fun t => productW (mates gs) k a b t * (test gs .both k t).toNat)
      (twin m k a b false ^ ns gs * twin m k a b true ^ nl gs) := by
  induction gs with
  | nil =>
    constructor <;> simp [rows,mates,productW,ns,nl,test]
  | cons g gs ih =>
    have e (mode : Mode) : (fun t => productW (mates (g::gs)) k a b t *
        (test (g::gs) mode k t).toNat) =
        fun t => weight k a b g.mate t * (g.ok mode k t).toNat *
          (productW (mates gs) k a b t * (test gs mode k t).toNat) := by
      funext t
      simp only [productW,mates,test,List.all_cons,List.map_cons,List.prod_cons,andMul]
      ac_rfl
    rw [e,e]
    have h := (groupPair m k a b hk g).mul ih
    have eq : twin m k a b false ^ ns (g::gs) * twin m k a b true ^ nl (g::gs) =
        twin m k a b g.box.isSome * (twin m k a b false ^ ns gs * twin m k a b true ^ nl gs) := by
      unfold ns nl
      cases p : g.box <;> simp [p,Nat.pow_succ] <;> ac_rfl
    rw [eq]
    exact h
end Counting.Corr
