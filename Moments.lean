import Overlap
import Events163
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def sq (f : Rank α → Nat) := fun a => f a * f a
structure Mom (m : Nat) (l k : List α) (f : Rank α → Nat) (n : Nat) : Prop where
  stable : ∀ x, x ∉ l → x ∉ k → ∀ r i, f (put r x i) = f r
  size : (l++k).Nodup → ∀ r, mass m k (sq (mass m l f)) r = n

theorem Mom.mul {l k u v : List α} {f g : Rank α → Nat} {m n p : Nat}
    (a : Mom m l k f n) (b : Mom m u v g p) :
    Mom m (l++u) (k++v) (fun t => f t * g t) (n*p) := by
  constructor
  · intro x r s t i
    simp only [List.mem_append,not_or] at r s
    rw [a.stable x r.1 s.1,b.stable x r.2 s.2]
  intro nd t
  simp only [List.nodup_append,List.mem_append] at nd
  have lk (x) (e : x ∈ l) : x ∉ k := fun h => nd.2.2 _ (.inl e) _ (.inl h) rfl
  have uv (x) (e : x ∈ u) : x ∉ v := fun h => nd.2.2 _ (.inr e) _ (.inr h) rfl
  have lu (x) (e : x ∈ l) : x ∉ u := fun h => nd.1.2.2 _ e _ h rfl
  have lv (x) (e : x ∈ l) : x ∉ v := fun h => nd.2.2 _ (.inl e) _ (.inr h) rfl
  have uk (x) (e : x ∈ u) : x ∉ k := fun h => nd.2.2 _ (.inr e) _ (.inl h) rfl
  have kv (x) (e : x ∈ k) : x ∉ v := fun h => nd.2.1.2.2 _ e _ h rfl
  have fu : Fixed u f := fun x h => a.stable x (fun e => lu x e h) (uk x h)
  have gl : Fixed l g := fun x h => b.stable x (lu x h) (lv x h)
  have fv : Fixed v f := fun x h => a.stable x (fun e => lv x e h) (fun e => kv x e h)
  have gk : Fixed k g := fun x h => b.stable x (fun e => uk x e h) (kv x h)
  have x : Fixed v (sq (mass m l f)) := by
    intro x hx r i
    simp only [sq,fixedMass m fv (fun y hy h => lv y h hy) x hx r i]
  have y : Fixed k (sq (mass m u g)) := by
    intro x hx r i
    simp only [sq,fixedMass m gk (fun y hy h => uk y h hy) x hx r i]
  have e : sq (mass m (l++u) (fun t => f t * g t)) =
      fun r => sq (mass m l f) r * sq (mass m u g) r := by
    funext r
    unfold sq
    rw [separate m fu gl lu]
    ac_rfl
  have dl := List.nodup_append.mpr (show l.Nodup ∧ k.Nodup ∧ ∀ i ∈ l, ∀ j ∈ k, i ≠ j from
    ⟨nd.1.1,nd.2.1.1,fun i hi j hj eq => lk i hi (eq.symm ▸ hj)⟩)
  have du := List.nodup_append.mpr (show u.Nodup ∧ v.Nodup ∧ ∀ i ∈ u, ∀ j ∈ v, i ≠ j from
    ⟨nd.1.2.1,nd.2.1.2.1,fun i hi j hj eq => uv i hi (eq.symm ▸ hj)⟩)
  rw [e,separate m x y kv,a.size dl,b.size du]

def bypass (k : Nat) (x : α) (f : Rank α → Nat) (r : Rank α) :=
  if high k r x then 1 else f r

theorem Mom.bypass {l u : List α} {f : Rank α → Nat} {m n : Nat}
    (a : Mom m l u f n) (k : Nat) (hk : k ≤ m) (x : α) :
    Mom m l (x::u) (Corr.bypass k x f) (k*n + (m-k)*(m^u.length*(m^l.length*m^l.length))) := by
  constructor
  · intro y r s t i
    simp only [List.mem_cons,not_or] at s
    simp only [Corr.bypass,high,other _ (Ne.symm s.1),a.stable y r s.2]
    rfl
  intro d r
  rw [List.nodup_append,List.nodup_cons] at d
  have nx : x ∉ l := fun h => d.2.2 x h x List.mem_cons_self rfl
  have nd : (l++u).Nodup := List.nodup_append.mpr
    ⟨d.1,d.2.1.2,fun y hy z hz => d.2.2 _ hy z (List.mem_cons_of_mem _ hz)⟩
  have e (t : Rank α) :
      mass m l (Corr.bypass k x f) t =
      if high k t x then m^l.length else mass m l f t := by
    unfold Corr.bypass high
    rw [freeze m l x nx (fun i s => if decide (k ≤ i) then 1 else f s)]
    split <;> simp [massConst]
  rw [step,← splitSum m k hk]
  apply cong
  intro i _
  have h : mass m u (sq (mass m l (Corr.bypass k x f))) (put r x i) =
      mass m u (fun t => if decide (k ≤ i) then m^l.length*m^l.length
                          else sq (mass m l f) t) (put r x i) := by
    rw [commutePut m u x d.2.1.1,commutePut m u x d.2.1.1]
    apply congrArg (fun w => mass m u w r)
    funext t
    simp only [sq,e,high,same]
    split <;> rfl
  rw [h]
  by_cases t : i < k
  · simp [t,Nat.not_le.mpr t,a.size nd]
  · simp [t,Nat.le_of_not_gt t,massConst]

theorem atom (m k : Nat) (hk : k ≤ m) (x : α) :
    Mom m [x] [] (fun t => (high k t x).toNat) ((m-k)*(m-k)) := by
  constructor
  · intro y h _ r i
    simp at h
    simp [high,other _ (Ne.symm h)]
  intro _ r
  simp only [zeroMass,sq,step,high,same]
  rw [branchSum m k hk Bool.toNat]
  simp [branch]

theorem emptyMom (m : Nat) : Mom (α := α) m [] [] (fun _ => 1) 1 :=
  ⟨fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩
end Counting.Corr
#print axioms Counting.Corr.Mom.bypass
