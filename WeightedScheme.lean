import WeightedMom
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def atomCost (m k a b : Nat) := k*((a*a)*((m-k)*(m-k))) + (m-k)*((b*m)*(b*m))
def blockCost (m k a b : Nat) := k*((a*a)*((m-k)*(m-k)*unitSq m k^3)) +
  (m-k)*(m^3*((b*m^4)*(b*m^4)))
def wsq (m k a b : Nat) := (atomCost m k b a)^3 *
  (blockCost m k a b * (blockCost m k a b * blockCost m k a b))
def anchors (s : Scheme α) := [s.x.first.mate,s.y.first.mate,s.z.first.mate]
def productW (l : List α) (k a b : Nat) (r : Rank α) :=
  (l.map (fun x => weight k a b x r)).prod
def coeff (s : Scheme α) (k a b : Nat) (r : Rank α) :=
  productW (mates s.base) k b a r * productW (anchors s) k a b r
theorem baseW (m k a b : Nat) (hk : k ≤ m) (gs : List (Group α)) :
    Mom m (rows gs) (mates gs)
      (fun t => productW (mates gs) k a b t * (test gs .hidden k t).toNat)
      (atomCost m k a b ^ gs.length) := by
  induction gs with
  | nil => exact emptyMom m
  | cons g gs ih =>
    have h := (atom m k hk g.row).gate k a b hk g.mate
    simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.pow_zero,Nat.pow_one,Nat.one_mul] at h
    have e : (fun t => productW (mates (g::gs)) k a b t * (test (g::gs) .hidden k t).toNat) =
        fun t => gate k a b g.mate (fun r => (high k r g.row).toNat) t *
          (productW (mates gs) k a b t * (test gs .hidden k t).toNat) := by
      funext t
      simp only [test,List.all_cons,andMul,Group.ok,pass,gate,bypass,productW,mates,
        List.map_cons,List.prod_cons]
      cases high k t g.mate <;> simp <;> ac_rfl
    rw [e,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact h.mul ih

theorem chunkW (m k a b : Nat) (hk : k ≤ m) (p : Chunk α) (len : p.rest.length = 3) :
    Mom m (rows p.items) (mates p.items)
      (fun t => weight k a b p.first.mate t * (p.ok .hidden k t).toNat) (blockCost m k a b) := by
  have h := ((atom m k hk p.first.row).mul (listMom m k hk p.rest)).gate k a b hk p.first.mate
  simp only [rows,mates,List.length_map,List.length_cons,len,List.cons_append,List.nil_append] at h
  have e : (fun t => weight k a b p.first.mate t * (p.ok .hidden k t).toNat) =
      gate k a b p.first.mate (fun t => (high k t p.first.row).toNat * (test p.rest .hidden k t).toNat) := by
    funext t
    simp only [Chunk.ok,Group.ok,pass,tailTest,gate,bypass]
    cases high k t p.first.mate <;> simp [andMul]
  rw [e]
  exact h

theorem schemeW (m k a b : Nat) (hk : k ≤ m) (s : Scheme α)
    (e : s.base.length = 3) (f : s.x.rest.length = 3)
    (g : s.y.rest.length = 3) (i : s.z.rest.length = 3) :
    Mom m (rows (flat s)) (mates (flat s)) (fun r => coeff s k a b r * H s k r) (wsq m k a b) := by
  have h := (baseW m k b a hk s.base).mul ((chunkW m k a b hk s.x f).mul
    ((chunkW m k a b hk s.y g).mul (chunkW m k a b hk s.z i)))
  rw [e] at h
  simp only [flat,rows,mates,List.map_append]
  have q : (fun r => coeff s k a b r * H s k r) = fun r =>
      (productW (mates s.base) k b a r * (test s.base .hidden k r).toNat) *
      ((weight k a b s.x.first.mate r * (s.x.ok .hidden k r).toNat) *
      ((weight k a b s.y.first.mate r * (s.y.ok .hidden k r).toNat) *
      (weight k a b s.z.first.mate r * (s.z.ok .hidden k r).toNat))) := by
    funext r
    simp only [H,Scheme.ok,andMul,coeff,anchors,productW,List.map_cons,List.prod_cons,
      List.map_nil,List.prod_nil,Nat.mul_one]
    ac_rfl
  rw [q]
  exact h
end Counting.Corr
#print axioms Counting.Corr.schemeW
