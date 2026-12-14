import Arith156
import Linked157
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
theorem raw  (m n : Nat) (pos : 0 < m) {l u z v w : List α} {f g : Rank α → Nat}
    (a : Mom m l z f n) (b : Mom m v w g n)
    (nl : (l++z).Nodup) (nv : (v++w).Nodup) (len : u.length = 54)
    (sz : z ⊆ u) (sw : w ⊆ u) (sub : l++v ⊆ u)
    (ll : l.length = 15) (lv : v.length = 15) (lz : z.length = 15) (lw : w.length = 15)
    (dis : ∀ x ∈ l, x ∉ v) (vz : ∀ x ∈ v, x ∉ z) (lW : ∀ x ∈ l, x ∉ w)
    (r : Rank α) :
    mass m u (fun t => f t * g t) r ≤ n * m^9 := by
  have hf : Fixed v f := fun x hx => a.stable _ (fun h => dis _ h hx) (vz _ hx)
  have hg : Fixed l g := fun x hx => b.stable _ (dis _ hx) (lW _ hx)
  have h := overlap m hf hg dis sub r
  have p := second m pos a nl sz len lz r
  have q := second m pos b nv sw len lw r
  unfold sq at p q
  rw [p,q,List.length_append,ll,lv] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n := 15+15))
  rw [Nat.mul_comm n,← Nat.mul_assoc,← Nat.pow_add]
  rw [Nat.two_mul] at h
  change _ ≤ m^39 * n
  omega

theorem boundUnion  (m : Nat) (l : List α) (len : l.length = 54) (r : Rank α)
    (a h j : Rank α → Bool) (ha : Inc (bit a)) (hh : Inc (bit (meet h j)))
    (k : Nat)
    (lim : mass m l (bit (meet h j)) r ≤ capped m k) :
    (mass m l (bit (join a h)) r + mass m l (bit (join a j)) r) * D m ≤
    mass m l (bit (join a (join h j))) r * D m +
    (mass m l (bit a) r * D m + (D m - mass m l (bit a) r) * (capped m k)) := by
  have identity : (fun t => bit (join a h) t + bit (join a j) t + bit a t * bit (meet h j) t) =
      (fun t => bit (join a (join h j)) t + bit a t + bit (meet h j) t) :=
    funext (fun t => combine (a t) (h t) (j t))
  have e := congrArg (fun f => mass m l f r) identity
  simp only [massPlus] at e
  have corr := harris m l ha hh r
  have limA := massMono m l (f := bit a) (g := fun _ => 1) r (fun _ => Bool.toNat_le _)
  rw [massConst,Nat.mul_one,len] at limA
  rw [len] at corr
  exact charge _ _ _ _ _ _ _ _ e corr limA lim


omit [DecidableEq α] in
theorem productPair (l : List α) (k a b : Nat) (r : Rank α) :
    productW l k a b r * productW l k b a r = (a*b)^l.length := by
  induction l with
  | nil => simp [productW]
  | cons x l ih =>
    have q : weight k a b x r * weight k b a x r = a*b := by
      unfold weight; split <;> first | rfl | exact Nat.mul_comm _ _
    rw [List.length_cons,Nat.pow_succ,← ih,← q]
    simp only [productW,List.map_cons,List.prod_cons]
    ac_rfl
omit [DecidableEq α] in
theorem permW {l u : List α} (h : l.Perm u) (k a b : Nat) (r : Rank α) :
    productW l k a b r = productW u k a b r := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [productW,List.map_cons,List.prod_cons] at *; rw [ih]
  | swap x y l => simp only [productW,List.map_cons,List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

structure Matched (s t : Scheme α) (x : α) : Prop extends Linked s t x where
  st : (anchors s).Perm (mates t.base)
  ts : (anchors t).Perm (mates s.base)
variable {s t : Scheme α} {x : α}
omit [DecidableEq α] in
theorem mulCoeff (h : Matched s t x) (k a b : Nat) (r : Rank α) :
    coeff s k a b r * coeff t k a b r = norm a b := by
  unfold coeff norm
  rw [permW h.st,permW h.ts]
  have p := productPair (mates s.base) k a b r
  have q := productPair (mates t.base) k a b r
  simp only [mates,List.length_map,h.fst.base,h.snd.base] at p q
  exact (by
    calc
      _ = (productW (mates s.base) k a b r * productW (mates s.base) k b a r) *
          (productW (mates t.base) k a b r * productW (mates t.base) k b a r) := by unfold mates; ac_rfl
      _ = _ := by unfold mates; rw [p,q])
end Counting.Corr
