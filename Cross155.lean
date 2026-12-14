import Monotone157
import Overlap
namespace Counting.Corr
variable {α : Type} [DecidableEq α]

theorem negative (m : Nat) (k : List α) {a d g : Rank α → Nat}
    (ha : Inc a) (hg : Inc g) (hd : ∀ t, a t + d t = 1) (r : Rank α) :
    m^k.length * mass m k (fun t => d t * g t) r ≤ mass m k g r * mass m k d r := by
  have h := harris m k ha hg r
  have e : mass m k a r + mass m k d r = m^k.length := by
    rw [← massPlus,show (fun t => a t + d t) = (fun _ => 1) from funext hd,massConst,Nat.mul_one]
  have p : mass m k (fun t => a t * g t) r + mass m k (fun t => d t * g t) r =
      mass m k g r := by
    rw [← massPlus]
    congr 2
    funext t
    rw [← Nat.add_mul,hd,Nat.one_mul]
  apply Nat.le_of_add_le_add_left (a := mass m k a r * mass m k g r)
  calc
    _ ≤ _ := Nat.add_le_add_right h _
    _ = _ := by rw [← Nat.mul_add,p,← e,Nat.add_mul,Nat.mul_comm (mass m k d r)]

theorem crossOne (m : Nat) {l k : List α} {a d f g w : Rank α → Nat}
    (ha : Inc a) (hg : Inc g) (hd : ∀ t, a t + d t = 1)
    (hf : Fixed k f) (hw : Fixed k w) (hgw : Fixed l (fun t => w t * g t))
    (dis : ∀ x ∈ l, x ∉ k) (r : Rank α) :
    m^k.length * mass m (l++k) (fun t => d t * (f t * (w t * g t))) r ≤
    mass m k (fun t => w t * g t) r * mass m (l++k) (fun t => f t * d t) r := by
  rw [massAppend,massAppend,← factor m l _ _ r (fixedMass m hgw dis),← massScale]
  apply massMono
  intro t
  change m^k.length * mass m k _ t ≤ mass m k _ t * mass m k _ t
  rw [show (fun s => d s * (f s * (w s * g s))) =
      (fun s => f s * (w s * (d s * g s))) by funext s; ac_rfl,
    factor m k _ _ t hf,factor m k _ _ t hw,factor m k _ _ t hw,factor m k _ _ t hf]
  calc
    _ = f t * (w t * (m^k.length * mass m k (fun s => d s * g s) t)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (negative m k ha hg hd t))
    _ = _ := by ac_rfl

theorem twoCross (x a b h j : Nat) (p : x ≤ j*a) (q : x ≤ h*b) :
    2*x ≤ h*a + j*b := by
  have u : x*x ≤ h*a*(j*b) := by
    calc
      _ ≤ _ := Nat.mul_le_mul p q
      _ = _ := by ac_rfl
  have e : (2*x)*(2*x) ≤ (h*a+j*b)*(h*a+j*b) := by
    calc
      _ = 2*(x*x)+2*(x*x) := by rw [← Nat.two_mul]; ac_rfl
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 2 u) (Nat.mul_le_mul_left 2 u)
      _ ≤ _ := Nat.add_le_add (squares (h*a) (j*b)) (Nat.le_refl _)
      _ = _ := by simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]; rw [Nat.mul_comm (j*b) (h*a)]; ac_rfl
  apply Nat.le_of_not_lt
  intro h'
  exact Nat.not_lt_of_le e (Nat.mul_self_lt_mul_self h')

theorem localCross (m : Nat) {l k : List α} {a d f g w v : Rank α → Nat}
    (ha : Inc a) (hf : Inc f) (hg : Inc g) (hd : ∀ t, a t + d t = 1)
    (fw : Fixed k (fun t => w t * f t)) (gv : Fixed l (fun t => v t * g t))
    (hw : Fixed l w) (hv : Fixed k v)
    (dis : ∀ x ∈ l, x ∉ k) (eq : l.length = k.length) (r : Rank α) :
    2*(m^l.length * mass m (l++k) (fun t => d t * ((w t * f t) * (v t * g t))) r) ≤
    mass m l (fun t => w t * f t) r * mass m (l++k) (fun t => w t * f t * d t) r +
    mass m k (fun t => v t * g t) r * mass m (l++k) (fun t => v t * g t * d t) r := by
  apply twoCross
  · rw [eq]
    exact crossOne m ha hg hd fw hv gv dis r
  · have e := crossOne m ha hf hd gv hw fw (fun x hx hy => dis x hy hx) r
    rw [massPerm m (List.perm_append_comm (l₁ := k) (l₂ := l)),
        massPerm m (List.perm_append_comm (l₁ := k) (l₂ := l))] at e
    rw [show (fun t => d t * (w t * f t * (v t * g t))) =
      (fun t => d t * (v t * g t * (w t * f t))) by funext t; ac_rfl]
    exact e
end Counting.Corr
