import Global155
import WeightedIntersection
namespace Counting.Corr
variable {α : Type} [DecidableEq α]
theorem biasSplit (m n : Nat) (pos : 0 < m) {l z u : List α} {f a d : Rank α → Nat}
    (hd : ∀ t, a t + d t = 1) (h : Mom m l z f n)
    (nl : (l++z).Nodup) (len : u.length = 54) (sz : z ⊆ u) (sl : l ⊆ u)
    (ll : l.length = 15) (lz : z.length = 15) (r : Rank α) :
    mass m u (bias m l f a) r + mass m u (bias m l f d) r = m^24*n := by
  rw [← massPlus,show (fun t => bias m l f a t + bias m l f d t) =
    (fun t => mass m l f t * f t) by
      funext t; unfold bias; rw [← Nat.mul_add,← Nat.mul_add,hd,Nat.mul_one]]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := l.length) pos)
  rw [← resampleMany m u l sl,show mass m l (fun t => mass m l f t * f t) =
    sq (mass m l f) by funext t; exact factor m l _ _ t (sameFixed m l f),
    second m pos h nl sz len lz r,ll,← Nat.mul_assoc,← Nat.pow_add]

theorem chargeCross (m n : Nat) (pos : 0 < m) {l k u z y : List α}
    {a d f g w v : Rank α → Nat}
    (ha : Inc a) (hf : Inc f) (hg : Inc g) (hd : ∀ t, a t + d t = 1)
    (p : Mom m l z (fun t => w t * f t) n) (q : Mom m k y (fun t => v t * g t) n)
    (hw : Fixed l w) (hv : Fixed k v)
    (nl : (l++z).Nodup) (nk : (k++y).Nodup) (len : u.length = 54)
    (sz : z ⊆ u) (sy : y ⊆ u) (sub : l++k ⊆ u)
    (ll : l.length = 15) (lk : k.length = 15) (lz : z.length = 15) (ly : y.length = 15)
    (dis : ∀ x ∈ l, x ∉ k) (kz : ∀ x ∈ k, x ∉ z) (ly' : ∀ x ∈ l, x ∉ y)
    (r : Rank α) :
    2*(m^15 * mass m u (fun t => d t * ((w t * f t) * (v t * g t))) r) +
    mass m u (bias m l (fun t => w t * f t) a) r +
    mass m u (bias m k (fun t => v t * g t) a) r ≤ 2*(m^24*n) := by
  have fw : Fixed k (fun t => w t * f t) := fun x hx =>
    p.stable _ (fun h => dis _ h hx) (kz _ hx)
  have gv : Fixed l (fun t => v t * g t) := fun x hx => q.stable _ (dis _ hx) (ly' _ hx)
  have e := globalCross m pos ha hf hg hd fw gv hw hv dis (ll.trans lk.symm) sub r
  rw [ll] at e
  have e1 := biasSplit m n pos hd p nl len sz (fun {_} h => sub (List.mem_append.mpr (.inl h))) ll lz r
  have e2 := biasSplit m n pos hd q nk len sy (fun {_} h => sub (List.mem_append.mpr (.inr h))) lk ly r
  omega
end Counting.Corr
