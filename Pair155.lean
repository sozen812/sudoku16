import Charge155
import Arith155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
structure PairCount (m : Nat) (l u : List α) (f g : Rank α → Nat) (n : Nat) : Prop where
  sub : l ⊆ u
  left : ∀ x, x ∉ u → ∀ r i, f (put r x i) = f r
  right : ∀ x, x ∉ u → ∀ r i, g (put r x i) = g r
  size : u.Nodup → ∀ r, mass m u (fun t => mass m l f t * g t) r = n

theorem PairCount.mul {l k u v : List α} {f g h j : Rank α → Nat} {m n p : Nat}
    (a : PairCount m l u f g n) (b : PairCount m k v h j p) :
    PairCount m (l++k) (u++v) (fun t => f t * h t) (fun t => g t * j t) (n*p) := by
  constructor
  · intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun e => a.sub e) (fun e => b.sub e))
  · intro x hx t i
    simp at hx
    rw [a.left x hx.1,b.left x hx.2]
  · intro x hx t i
    simp at hx
    rw [a.right x hx.1,b.right x hx.2]
  intro nd r
  obtain ⟨nu,nv,d⟩ := List.nodup_append.mp nd
  have uv (x) (e : x ∈ u) : x ∉ v := fun h => d _ e _ h rfl
  have vu (x) (e : x ∈ v) : x ∉ u := fun h => uv _ h e
  have fk : Fixed k f := fun x e => a.left x (vu _ (b.sub e))
  have hl : Fixed l h := fun x e => b.left x (uv _ (a.sub e))
  have e : (fun t => mass m (l++k) (fun s => f s * h s) t * (g t * j t)) =
      fun t => (mass m l f t * g t) * (mass m k h t * j t) := by
    funext t
    rw [separate m fk hl (fun x hx h => uv x (a.sub hx) (b.sub h))]
    ac_rfl
  have fv : Fixed v f := fun x e => a.left x (vu x e)
  have hu : Fixed u h := fun x e => b.left x (uv x e)
  have x : Fixed v (fun t => mass m l f t * g t) := by
    intro y hy t i
    dsimp only
    rw [fixedMass m fv (fun z hz h => vu z hz (a.sub h)) y hy,a.right y (vu y hy)]
  have y : Fixed u (fun t => mass m k h t * j t) := by
    intro z hz t i
    dsimp only
    rw [fixedMass m hu (fun z hz h => uv z hz (b.sub h)) z hz,b.right z (uv z hz)]
  rw [e,separate m x y uv,a.size nu,b.size nv]

theorem fixedChoose (m : Nat) {l : List α} (k : Nat) (x : α) (hx : x ∉ l)
    (f h : Rank α → Nat) (r : Rank α) :
    mass m l (fun t => if high k t x then f t else h t) r =
    if high k r x then mass m l f r else mass m l h r := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    simp at hx
    have e (i) : high k (put r y i) x = high k r x := by simp [high,put,hx.1]
    cases z : high k r x <;> simp [step,ih hx.2,e,z]

theorem PairCount.choose {l u : List α} {f g h j : Rank α → Nat} {m n p : Nat}
    (a : PairCount m l u f g n) (b : PairCount m l u h j p)
    (k : Nat) (x : α) (hu : x ∈ u) (hl : u.Nodup → x ∉ l)
    (g0 : ∀ t, high k t x = false → g t = 0)
    (j0 : ∀ t, high k t x = true → j t = 0) :
    PairCount m l u (fun t => if high k t x then f t else h t)
      (fun t => g t + j t) (n+p) := by
  refine ⟨a.sub,?_,?_,?_⟩
  · intro y hy t i
    have ne : x ≠ y := fun e => hy (e ▸ hu)
    simp only [a.left y hy,b.left y hy,high,put,ne,↓reduceIte]
    rfl
  · intro y hy t i
    rw [a.right y hy,b.right y hy]
  intro nd r
  rw [← a.size nd r,← b.size nd r,← massPlus]
  congr 2
  funext t
  rw [fixedChoose m k x (hl nd)]
  cases e : high k t x
  · simp [g0 t e]
  · simp [j0 t e]
end Counting.Corr
