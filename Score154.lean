import Family154
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α] {s t : Scheme α} {x : α}
private theorem via154 (A B C E L J : Nat)
    (lo : L ≤ A) (lo' : L ≤ B)
    (h : A+B ≤ 2*(C*D 512+E)) (q : 101*512^109 + 256*E < 256*(L+J*D 512)) :
    101*512^55 < 256*(C+J) := by
  have z := Nat.le_trans (Nat.add_le_add lo lo') h
  rw [← Nat.two_mul] at z
  have v : L+J*D 512 ≤ (C+J)*D 512+E := by
    rw [Nat.add_mul,Nat.add_right_comm]
    exact Nat.add_le_add_right (Nat.le_of_mul_le_mul_left z (by decide)) _
  have w := Nat.lt_of_lt_of_le q (Nat.mul_le_mul_left 256 v)
  rw [Nat.mul_add] at w
  have u := Nat.lt_of_add_lt_add_right w
  unfold D at u
  rw [Nat.pow_add 512 55 54,← Nat.mul_assoc,← Nat.mul_assoc] at u
  exact Nat.lt_of_mul_lt_mul_right u

set_option maxRecDepth 14000 in
theorem integrated154 (h : Matched s t x) (r : Rank α) :
    101*512^55 < 256*(S (List.range 512) (fun i => mass 512 s.cells (triple s t (i+1)) r)
       + allBonus154 512) := by
  obtain ⟨a,b,c,fs⟩ := h.fst.ready.2.2
  obtain ⟨d,e,f,ft⟩ := h.snd.ready.2.2
  have q := mono (List.range 512)
    (f := fun i => gain155 512 (i+1) a b c + gain155 512 (i+1) d e f)
    (g := fun i => 2*(mass 512 s.cells (triple s t (i+1)) r * D 512 + loss155 512 (i+1)))
    (fun i hi => step155 h 512 _ (by decide) (List.mem_range.mp hi) fs ft r)
  simp only [plus,scale,rightScale] at q
  exact via154 _ _ _ _ _ _ (gainBound155 _ _ _ fs.sum) (gainBound155 _ _ _ ft.sum) q enough154

def Improved (s t : Scheme α) (x : α) (sc : Rank α → Nat) :=
  ∀ i < 512, ∀ r, mass 512 s.cells (triple s t (i+1)) r + bonus154 512 (i+1) ≤
    mass 512 s.cells (fun a => sc (put a x i)) r

theorem local154 (h : Matched s t x) {sc : Rank α → Nat} (a : Improved s t x sc) (r : Rank α) :
    101*512^55 < 256 * mass 512 (x::s.cells) sc r := by
  rw [step]
  apply Nat.lt_of_lt_of_le (integrated154 h r)
  apply Nat.mul_le_mul_left
  unfold allBonus154
  rw [← plus]
  apply mono
  intro i hi
  rw [commutePut _ _ _ (List.nodup_cons.mp h.fst.ready.1).1]
  exact a i (List.mem_range.mp hi) r
private theorem finish (A B C : Nat) (pos : 0 < A)
    (h : 256 * (A * (101*B+1)) ≤ B * (256 * C)) : A * 101 < C := by
  apply Nat.lt_of_mul_lt_mul_left (a := 256*B)
  calc
    _ = 256*(A*(101*B)) := by ac_rfl
    _ < 256*(A*(101*B+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos) (by decide)
    _ ≤ _ := h
    _ = _ := by ac_rfl
theorem many154 {l : List α} (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs js : α → Scheme α) (h : ∀ x, Matched (gs x) (js x) x)
    (sc : α → Rank α → Nat) (good : ∀ x, Improved (gs x) (js x) x (sc x)) :
    ∃ a, 101 < S l (fun x => sc x a) := by
  let m := 512
  let r : Rank α := fun _ => 0
  let cells := fun x => x :: (gs x).cells
  apply average m l r
  have bound (x : α) (hx : x ∈ l) :
      m^l.length * (101*m^55+1) ≤ m^55 * (256 * mass m l (sc x) r) := by
    have w := (h x).fst.ready.2.1
    have inside : cells x ⊆ l := fun {_} _ => all _
    have width : (cells x).length = 55 := by simp only [cells,List.length_cons,w]
    have q (t : Rank α) : 101*m^55+1 ≤ mass m (cells x) (fun z => 256 * sc x z) t := by
      rw [massScale]
      exact local154 (h x) (good x) t
    have e := massMono m l (f := fun _ => 101*m^55+1)
      (g := mass m (cells x) (fun z => 256 * sc x z)) r q
    rw [massConst,resampleMany m l _ inside,width,massScale] at e
    exact e
  have s := mono l (f := fun _ => m^l.length * (101*m^55+1))
    (g := fun x => m^55 * (256 * mass m l (sc x) r)) bound
  rw [constant,scale,scale] at s
  rw [massSum]
  change m^l.length * 101 < S l (fun x => mass m l (sc x) r)
  rw [len] at s ⊢
  exact finish _ _ _ (Nat.pow_pos (by decide)) s
end Counting.Corr
#print axioms Counting.Corr.many154
