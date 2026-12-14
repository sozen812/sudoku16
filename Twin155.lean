import Chunk155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
theorem schemePair (m k a b : Nat) (hk : k ≤ m) (s : Scheme α)
    {x y z : Kind} (fit : s.Fits x y z)
    (f : s.x.rest.length = 3) (g : s.y.rest.length = 3) (i : s.z.rest.length = 3) :
    PairCount m (rows (flat s)) s.cells
      (fun r => coeff s k a b r * H s k r)
      (fun r => coeff s k a b r * (s.ok .both k r).toNat)
      (twinWays m k a b x y z) := by
  have h := (groupMany m k b a hk s.base).mul ((chunkPair m k a b hk s.x f fit.fx).mul
    ((chunkPair m k a b hk s.y g fit.fy).mul (chunkPair m k a b hk s.z i fit.fz)))
  simp only [fit.sh,fit.lg,Nat.pow_zero,Nat.mul_one] at h
  simp only [flat,rows,List.map_append,H]
  have q (mode : Mode) : (fun r => coeff s k a b r * (s.ok mode k r).toNat) = fun r =>
      (productW (mates s.base) k b a r * (test s.base mode k r).toNat) *
      ((weight k a b s.x.first.mate r * (s.x.ok mode k r).toNat) *
      ((weight k a b s.y.first.mate r * (s.y.ok mode k r).toNat) *
      (weight k a b s.z.first.mate r * (s.z.ok mode k r).toNat))) := by
    funext r
    simp only [Scheme.ok,andMul,coeff,anchors,productW,List.map_cons,List.prod_cons,
      List.map_nil,List.prod_nil,Nat.mul_one]
    ac_rfl
  rw [q,q]
  exact h

theorem twinMass (m k a b : Nat) (hk : k ≤ m) (s : Scheme α)
    {x y z : Kind} (fit : s.Fits x y z)
    (f : s.x.rest.length = 3) (g : s.y.rest.length = 3) (i : s.z.rest.length = 3)
    (nd : s.cells.Nodup) (r : Rank α) :
    mass m s.cells (bias m (rows (flat s)) (fun t => coeff s k a b t * H s k t)
      (fun t => (s.ok .naked k t).toNat)) r = twinWays m k a b x y z := by
  have h := (schemePair m k a b hk s fit f g i).size nd r
  have e : (fun t => coeff s k a b t * (s.ok .both k t).toNat) =
      fun t => coeff s k a b t * H s k t * (s.ok .naked k t).toNat := by
    funext t
    rw [schemeBoth,andMul]
    unfold H
    ac_rfl
  simp only [show ∀ t, coeff s k a b t * (s.ok .both k t).toNat = coeff s k a b t * H s k t * (s.ok .naked k t).toNat from congrFun e] at h
  exact h
end Counting.Corr
#print axioms Counting.Corr.twinMass
