import Twin155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α] {s t : Scheme α} {x : α}
theorem fixedProduct (k a b : Nat) (l u : List α) (dis : ∀ x ∈ l, x ∉ u) :
    Fixed l (productW u k a b) := by
  intro x hx r i
  unfold productW
  congr 1
  apply List.map_congr_left
  intro y hy
  have ne : y ≠ x := fun e => dis x hx (e ▸ hy)
  simp [weight,high,put,ne]
theorem fixedCoeff (k a b : Nat) (h : Side s x) : Fixed (rows (flat s)) (coeff s k a b) := by
  have ne (y) (hy : y ∈ rows (flat s)) : y ∉ mates (flat s) :=
    fun e => (List.nodup_append.mp h.nd).2.2 _ hy _ e rfl
  have p : mates s.base ⊆ mates (flat s) := by
    simp only [mates,flat,List.map_append]; exact List.subset_append_left ..
  have q : anchors s ⊆ mates (flat s) := by
    intro y hy
    simp [anchors] at hy
    rcases hy with rfl|rfl|rfl <;> simp [mates,flat,Chunk.items]
  intro y hy r i
  unfold coeff
  rw [fixedProduct k b a _ _ (fun z hz e => ne z hz (p e)) y hy,
    fixedProduct k a b _ _ (fun z hz e => ne z hz (q e)) y hy]
def extra (s t : Scheme α) (k : Nat) (r : Rank α) :=
  (!(s.ok .naked k r)).toNat * (H s k r * H t k r)
theorem matchedCross (h : Matched s t x) (m k v w : Nat) (pos : 0 < m) (hk : k ≤ m)
    {a1 a2 a3 b1 b2 b3 : Kind} (fs : s.Fits a1 a2 a3) (ft : t.Fits b1 b2 b3) (r : Rank α) :
    2 * (m^15 * (norm v w * mass m s.cells (extra s t k) r)) +
    twinWays m k v w a1 a2 a3 + twinWays m k v w b1 b2 b3 ≤ 2*(m^24*wsq m k v w) := by
  have a := h.fst
  have b := h.snd
  have up : Up (s.ok .naked k) := by rw [flatNaked]; exact testUp _ _ _
  let d := fun r => (!(s.ok .naked k r)).toNat
  have hd : ∀ r, bit (s.ok .naked k) r + d r = 1 := by
    intro r; unfold bit d; cases s.ok .naked k r <;> rfl
  have main := chargeCross m (wsq m k v w) pos (f := H s k) (g := H t k)
    up.inc (hiddenUp s k).inc (hiddenUp t k).inc hd
    (schemeW m k v w hk s a.base a.a a.b a.c) (schemeW m k v w hk t b.base b.a b.b b.c)
    (fixedCoeff k v w a) (fixedCoeff k v w b)
    a.nd b.nd a.ready.2.1 (mateSub s) (fun {_} e => h.perm.mem_iff.mp (mateSub t e))
    (by intro y e; exact (List.mem_append.mp e).elim (fun z => rowSub s z) (fun z => h.perm.mem_iff.mp (rowSub t z)))
    (by simp [rows,a.len]) (by simp [rows,b.len]) (by simp [mates,a.len]) (by simp [mates,b.len])
    h.dis h.vz h.lw r
  have eq : (fun r => d r * (coeff s k v w r * H s k r * (coeff t k v w r * H t k r))) =
      fun r => norm v w * extra s t k r := by
    funext z
    rw [← mulCoeff h k v w z]
    unfold extra d
    ac_rfl
  have ts := twinMass m k v w hk s fs a.a a.b a.c (List.nodup_cons.mp a.ready.1).2 r
  have tt := twinMass m k v w hk t ft b.a b.b b.c (List.nodup_cons.mp b.ready.1).2 r
  rw [massPerm m h.perm,← h.sameA] at tt
  unfold bit at main
  rw [eq,massScale,ts,tt] at main
  exact main
end Counting.Corr
