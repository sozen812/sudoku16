import Events163
import Arithmetic163
namespace Counting.Boost
variable {α : Type} [DecidableEq α]
omit [DecidableEq α] in
theorem chunkBoth (p : Chunk α) (k : Nat) (r : Rank α) :
    p.ok .both k r = (p.ok .naked k r && p.ok .hidden k r) := by
  simp only [Chunk.ok,tailTest,Group.ok,pass,testBoth]
  cases high k r p.first.mate <;> simp <;> ac_rfl

omit [DecidableEq α] in
theorem schemeBoth (s : Scheme α) (k : Nat) (r : Rank α) :
    s.ok .both k r = (s.ok .naked k r && s.ok .hidden k r) := by
  simp only [Scheme.ok,chunkBoth,testBoth]
  ac_rfl

def either (s : Scheme α) (k : Nat) (r : Rank α) :=
  (s.ok .naked k r || s.ok .hidden k r).toNat
theorem orCount (m k : Nat) (hk : k ≤ m) {s : Scheme α}
    {a b c : Kind} (fit : s.Fits a b c) (nd : s.cells.Nodup) (r : Rank α) :
    mass m s.cells (either s k) r = union m k a b c := by
  have e : (fun t => either s k t + (s.ok .both k t).toNat) =
      (fun t => (s.ok .naked k t).toNat + (s.ok .hidden k t).toNat) := by
    funext t
    rw [schemeBoth,either]
    cases s.ok .naked k t <;> cases s.ok .hidden k t <;> rfl
  have h := congrArg (fun f => mass m s.cells f r) e
  simp only [massPlus,(schemeCounted m k hk _ fit).size nd] at h
  unfold union
  omega

def score (m : Nat) (s : Scheme α) (x : α) (r : Rank α) :=
  if r x < m then either s (r x+1) r else 0

theorem localSize (m : Nat) {s : Scheme α} {a b c : Kind} (fit : s.Fits a b c) (x : α)
    (nd : (x :: s.cells).Nodup) (r : Rank α) :
    mass m (x :: s.cells) (score m s x) r = total m a b c := by
  rw [step,total]
  apply Counting.cong
  intro i hi
  have lt := List.mem_range.mp hi
  obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
  unfold score
  rw [freeze m _ x nx (fun j t => if j < m then either s (j+1) t else 0)]
  simp only [same,lt,↓reduceIte]
  exact orCount m _ lt fit d _

def Ready (s : Scheme α) (x : α) :=
  (x::s.cells).Nodup ∧ s.cells.length = 54 ∧ ∃ a b c, s.Fits a b c
private theorem finish (A B C : Nat) (pos : 0 < A)
    (h : 256 * (A * (92*B+1)) ≤ B * (256 * C)) : A * 92 < C := by
  apply Nat.lt_of_mul_lt_mul_left (a := 256*B)
  calc
    _ = 256*(A*(92*B)) := by ac_rfl
    _ < 256*(A*(92*B+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos) (by decide)
    _ ≤ _ := h
    _ = _ := by ac_rfl
theorem many {l : List α} (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs : α → Scheme α) (h : ∀ x, Ready (gs x) x) :
    ∃ a, 92 < S l (fun x => score 256 (gs x) x a) := by
  let m := 256
  let r : Rank α := fun _ => 0
  let cells := fun x => x :: (gs x).cells
  let sc := fun (x : α) => score m (gs x) x
  apply average m l r
  have bound (x : α) (hx : x ∈ l) :
      m^l.length * (92*m^55+1) ≤ m^55 * (256 * mass m l (sc x) r) := by
    obtain ⟨nd,w,a,b,c,fit⟩ := h x
    have inside : cells x ⊆ l := fun {_} _ => all _
    have width : (cells x).length = 55 := by simp only [cells,List.length_cons,w]
    have ar : 92*m^55+1 ≤ 256 * total m a b c := enough163 a b c fit.sum
    have q (t : Rank α) : 92*m^55+1 ≤ mass m (cells x) (fun z => 256 * sc x z) t := by
      rw [massScale]
      exact Nat.le_trans ar (Nat.mul_le_mul_left _ (Nat.le_of_eq (localSize m fit x nd t).symm))
    have e := massMono m l (f := fun _ => 92*m^55+1)
      (g := mass m (cells x) (fun z => 256 * sc x z)) r q
    rw [massConst,resampleMany m l _ inside,width,massScale] at e
    exact e
  have s := mono l (f := fun _ => m^l.length * (92*m^55+1))
    (g := fun x => m^55 * (256 * mass m l (sc x) r)) bound
  rw [constant,scale,scale] at s
  rw [massSum]
  change m^l.length * 92 < S l (fun x => mass m l (sc x) r)
  rw [len] at s ⊢
  exact finish _ _ _ (Nat.pow_pos (by decide)) s
end Counting.Boost
#print axioms Counting.Boost.many
