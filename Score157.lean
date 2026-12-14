import Linked157
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α] {s t : Scheme α} {x : α}
theorem minSide (a : Side s x) (r : Rank α) :
    minimum ≤ S (List.range 256) (fun i => mass 256 s.cells (either s (i+1)) r) := by
  obtain ⟨nd,_,b,c,d,fit⟩ := a.ready
  apply Nat.le_trans (minBound _ _ _ fit.sum)
  exact Nat.le_of_eq (Counting.cong _ (fun i hi =>
    (orCount 256 _ (List.mem_range.mp hi) fit (List.nodup_cons.mp nd).2 r).symm))

private theorem via (A B C J E F N L : Nat)
    (lo : L ≤ A) (lo' : L ≤ B)
    (h : (A+B)*J ≤ C*J+E) (q : N*J + F*E < F*((L+L)*J)) : N < F*C := by
  have r := Nat.mul_le_mul_left F (Nat.le_trans
    (Nat.mul_le_mul_right J (Nat.add_le_add lo lo')) h)
  rw [Nat.mul_add,← Nat.mul_assoc F C J] at r
  have u := Nat.lt_of_lt_of_le q r
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right u)

set_option maxRecDepth 6000 in
theorem integrated (h : Linked s t x) (r : Rank α) :
    98*256^55 < 256*S (List.range 256) (fun i => mass 256 s.cells (triple s t (i+1)) r) := by
  have q := mono (List.range 256)
    (f := fun i => (mass 256 s.cells (either s (i+1)) r + mass 256 t.cells (either t (i+1)) r)*D 256)
    (g := fun i => mass 256 s.cells (triple s t (i+1)) r * D 256 + penalty 256 (i+1))
    (fun i hi => chargeStep h 256 _ (by decide) (List.mem_range.mp hi) r)
  simp only [plus,rightScale] at q
  exact via _ _ _ _ _ _ _ _ (minSide h.fst r) (minSide h.snd r) q Corr.enough

def score (m : Nat) (s t : Scheme α) (x : α) (r : Rank α) :=
  if r x < m then triple s t (r x+1) r else 0
theorem localSize (h : Linked s t x) (r : Rank α) :
    98*256^55 < 256 * mass 256 (x::s.cells) (score 256 s t x) r := by
  rw [step]
  apply Nat.lt_of_lt_of_eq (integrated h r)
  apply congrArg (fun v => 256*v)
  apply Counting.cong
  intro i hi
  have lt := List.mem_range.mp hi
  have nx := (List.nodup_cons.mp h.fst.ready.1).1
  unfold score
  rw [freeze 256 _ x nx (fun j t' => if j < 256 then triple s t (j+1) t' else 0)]
  simp only [same,lt,↓reduceIte]
  have stable {b c d : Kind} (z : Scheme α) (q : x ∉ z.cells) (f : z.Fits b c d) (mode : Mode) (a : Rank α) :
      z.ok mode (i+1) (put a x i) = z.ok mode (i+1) a :=
    (schemeCounted 256 _ lt mode f).stable x q a i
  obtain ⟨b,c,d,f⟩ := h.fst.ready.2.2
  obtain ⟨b',c',d',f'⟩ := h.snd.ready.2.2
  rw [commutePut _ _ _ nx]
  have nt := (List.nodup_cons.mp h.snd.ready.1).1
  simp only [triple,bit,join,stable s nx f,stable t nt f']
  rfl
private theorem finish (A B C : Nat) (pos : 0 < A)
    (h : 256 * (A * (98*B+1)) ≤ B * (256 * C)) : A * 98 < C := by
  apply Nat.lt_of_mul_lt_mul_left (a := 256*B)
  calc
    _ = 256*(A*(98*B)) := by ac_rfl
    _ < 256*(A*(98*B+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos) (by decide)
    _ ≤ _ := h
    _ = _ := by ac_rfl
theorem many {l : List α} (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs js : α → Scheme α) (h : ∀ x, Linked (gs x) (js x) x) :
    ∃ a, 98 < S l (fun x => score 256 (gs x) (js x) x a) := by
  let m := 256
  let r : Rank α := fun _ => 0
  let cells := fun x => x :: (gs x).cells
  let sc := fun (x : α) => score m (gs x) (js x) x
  apply average m l r
  have bound (x : α) (hx : x ∈ l) :
      m^l.length * (98*m^55+1) ≤ m^55 * (256 * mass m l (sc x) r) := by
    have w := (h x).fst.ready.2.1
    have inside : cells x ⊆ l := fun {_} _ => all _
    have width : (cells x).length = 55 := by simp only [cells,List.length_cons,w]
    have q (t : Rank α) : 98*m^55+1 ≤ mass m (cells x) (fun z => 256 * sc x z) t := by
      rw [massScale]
      exact localSize (h x) t
    have e := massMono m l (f := fun _ => 98*m^55+1)
      (g := mass m (cells x) (fun z => 256 * sc x z)) r q
    rw [massConst,resampleMany m l _ inside,width,massScale] at e
    exact e
  have s := mono l (f := fun _ => m^l.length * (98*m^55+1))
    (g := fun x => m^55 * (256 * mass m l (sc x) r)) bound
  rw [constant,scale,scale] at s
  rw [massSum]
  change m^l.length * 98 < S l (fun x => mass m l (sc x) r)
  rw [len] at s ⊢
  exact finish _ _ _ (Nat.pow_pos (by decide)) s
end Counting.Corr
#print axioms Counting.Corr.many
