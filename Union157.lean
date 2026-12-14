import Arith157
namespace Counting.Corr
variable {α : Type} [DecidableEq α]
def bit (f : Rank α → Bool) := fun r => (f r).toNat
def join (f g : Rank α → Bool) := fun t => f t || g t
def meet (f g : Rank α → Bool) := fun t => f t && g t

theorem combine (x y z : Bool) :
    (x || y).toNat + (x || z).toNat + x.toNat * (y && z).toNat =
    (x || (y || z)).toNat + x.toNat + (y && z).toNat := by
  revert x y z; decide
theorem charge (a b c d e f g j : Nat)
    (count : a+b+f = c+d+e) (corr : d*e ≤ j*f)
    (maxd : d ≤ j) (maxe : e ≤ g) :
    (a+b)*j ≤ c*j + (d*j+(j-d)*g) := by
  have h := congrArg (fun x => x*j) count
  have s := Nat.mul_le_mul_left (j-d) maxe
  rw [Nat.sub_mul] at s
  have t := Nat.mul_le_mul_right e maxd
  simp only [Nat.add_mul] at h
  rw [Nat.mul_comm j f] at corr
  rw [Nat.mul_comm j e] at t s
  rw [Nat.add_mul]
  omega

theorem unionBound (m : Nat) (l : List α) (len : l.length = 54) (r : Rank α)
    (a h j : Rank α → Bool) (ha : Inc (bit a)) (hh : Inc (bit (meet h j)))
    (k : Nat)
    (lim : mass m l (bit (meet h j)) r ≤ schemeSq m k * m^9) :
    (mass m l (bit (join a h)) r + mass m l (bit (join a j)) r) * D m ≤
    mass m l (bit (join a (join h j))) r * D m +
    (mass m l (bit a) r * D m + (D m - mass m l (bit a) r) * (schemeSq m k * m^9)) := by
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

theorem second (m : Nat) (pos : 0 < m) {l u z : List α} {f : Rank α → Nat}
    {n : Nat} (mom : Mom m l z f n) (nd : (l++z).Nodup) (sub : z ⊆ u)
    (len : u.length = 54) (lenz : z.length = 15) (r : Rank α) :
    mass m u (sq (mass m l f)) r = m^39 * n := by
  have e : mass m z (sq (mass m l f)) = fun _ => n := funext (mom.size nd)
  have h := resampleMany m u z sub (sq (mass m l f)) r
  rw [e,massConst,len,lenz] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos pos (n := 15))
  rw [← h,← Nat.mul_assoc,← Nat.pow_add]

theorem intersection (m k : Nat) (pos : 0 < m) {l u z v w : List α} {f g : Rank α → Bool}
    (a : Mom m l z (bit f) (schemeSq m k)) (b : Mom m v w (bit g) (schemeSq m k))
    (nl : (l++z).Nodup) (nv : (v++w).Nodup) (len : u.length = 54)
    (sz : z ⊆ u) (sw : w ⊆ u) (sub : l++v ⊆ u)
    (ll : l.length = 15) (lv : v.length = 15) (lz : z.length = 15) (lw : w.length = 15)
    (dis : ∀ x ∈ l, x ∉ v) (vz : ∀ x ∈ v, x ∉ z) (lW : ∀ x ∈ l, x ∉ w)
    (r : Rank α) :
    mass m u (bit (meet f g)) r ≤ schemeSq m k * m^9 := by
  have hf : Fixed v (bit f) := fun x hx => a.stable _ (fun h => dis _ h hx) (vz _ hx)
  have hg : Fixed l (bit g) := fun x hx => b.stable _ (dis _ hx) (lW _ hx)
  have h := overlap m hf hg dis sub r
  have eq : (fun t => bit f t * bit g t) = bit (meet f g) :=
    funext fun t => (andMul (f t) (g t)).symm
  have p := second m pos a nl sz len lz r
  have q := second m pos b nv sw len lw r
  unfold sq at p q
  rw [p,q,eq,List.length_append,ll,lv] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n := 15+15))
  rw [Nat.mul_comm (schemeSq m k),← Nat.mul_assoc,← Nat.pow_add]
  rw [Nat.two_mul] at h
  change _ ≤ m^39 * schemeSq m k
  omega
end Counting.Corr
