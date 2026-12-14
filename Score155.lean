import Step155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α] {s t : Scheme α} {x : α}
private theorem via155 (A B C E L : Nat)
    (lo : L ≤ A) (lo' : L ≤ B)
    (h : A+B ≤ 2*(C*D 512+E)) (q : 100*512^109 + 256*E < 256*L) :
    100*512^55 < 256*C := by
  have z := Nat.le_trans (Nat.add_le_add lo lo') h
  rw [← Nat.two_mul] at z
  have w := Nat.lt_of_lt_of_le q (Nat.mul_le_mul_left 256 (Nat.le_of_mul_le_mul_left z (by decide)))
  rw [Nat.mul_add] at w
  have u := Nat.lt_of_add_lt_add_right w
  unfold D at u
  rw [Nat.pow_add 512 55 54,← Nat.mul_assoc,← Nat.mul_assoc] at u
  exact Nat.lt_of_mul_lt_mul_right u

set_option maxRecDepth 14000 in
theorem integratedW (h : Matched s t x) (r : Rank α) :
    100*512^55 < 256*S (List.range 512) (fun i => mass 512 s.cells (triple s t (i+1)) r) := by
  obtain ⟨a,b,c,fs⟩ := h.fst.ready.2.2
  obtain ⟨d,e,f,ft⟩ := h.snd.ready.2.2
  have q := mono (List.range 512)
    (f := fun i => gain155 512 (i+1) a b c + gain155 512 (i+1) d e f)
    (g := fun i => 2*(mass 512 s.cells (triple s t (i+1)) r * D 512 + loss155 512 (i+1)))
    (fun i hi => step155 h 512 _ (by decide) (List.mem_range.mp hi) fs ft r)
  simp only [plus,scale,rightScale] at q
  exact via155 _ _ _ _ _ (gainBound155 _ _ _ fs.sum) (gainBound155 _ _ _ ft.sum) q lossBound155

def scoreW (m : Nat) (s t : Scheme α) (x : α) (r : Rank α) :=
  if r x < m then triple s t (r x+1) r else 0
theorem localSizeW (h : Matched s t x) (r : Rank α) :
    100*512^55 < 256 * mass 512 (x::s.cells) (scoreW 512 s t x) r := by
  rw [step]
  apply Nat.lt_of_lt_of_eq (integratedW h r)
  apply congrArg (fun v => 256*v)
  apply Counting.cong
  intro i hi
  have lt := List.mem_range.mp hi
  have nx := (List.nodup_cons.mp h.fst.ready.1).1
  unfold scoreW
  rw [freeze 512 _ x nx (fun j t' => if j < 512 then triple s t (j+1) t' else 0)]
  simp only [same,lt,↓reduceIte]
  have stable {b c d : Kind} (z : Scheme α) (q : x ∉ z.cells) (f : z.Fits b c d) (mode : Mode) (a : Rank α) :
      z.ok mode (i+1) (put a x i) = z.ok mode (i+1) a :=
    (schemeCounted 512 _ lt mode f).stable x q a i
  obtain ⟨b,c,d,f⟩ := h.fst.ready.2.2
  obtain ⟨b',c',d',f'⟩ := h.snd.ready.2.2
  rw [commutePut _ _ _ nx]
  have nt := (List.nodup_cons.mp h.snd.ready.1).1
  simp only [triple,bit,join,stable s nx f,stable t nt f']
  rfl
private theorem finish (A B C : Nat) (pos : 0 < A)
    (h : 256 * (A * (100*B+1)) ≤ B * (256 * C)) : A * 100 < C := by
  apply Nat.lt_of_mul_lt_mul_left (a := 256*B)
  calc
    _ = 256*(A*(100*B)) := by ac_rfl
    _ < 256*(A*(100*B+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos) (by decide)
    _ ≤ _ := h
    _ = _ := by ac_rfl
theorem manyW {l : List α} (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs js : α → Scheme α) (h : ∀ x, Matched (gs x) (js x) x) :
    ∃ a, 100 < S l (fun x => scoreW 512 (gs x) (js x) x a) := by
  let m := 512
  let r : Rank α := fun _ => 0
  let cells := fun x => x :: (gs x).cells
  let sc := fun (x : α) => scoreW m (gs x) (js x) x
  apply average m l r
  have bound (x : α) (hx : x ∈ l) :
      m^l.length * (100*m^55+1) ≤ m^55 * (256 * mass m l (sc x) r) := by
    have w := (h x).fst.ready.2.1
    have inside : cells x ⊆ l := fun {_} _ => all _
    have width : (cells x).length = 55 := by simp only [cells,List.length_cons,w]
    have q (t : Rank α) : 100*m^55+1 ≤ mass m (cells x) (fun z => 256 * sc x z) t := by
      rw [massScale]
      exact localSizeW (h x) t
    have e := massMono m l (f := fun _ => 100*m^55+1)
      (g := mass m (cells x) (fun z => 256 * sc x z)) r q
    rw [massConst,resampleMany m l _ inside,width,massScale] at e
    exact e
  have s := mono l (f := fun _ => m^l.length * (100*m^55+1))
    (g := fun x => m^55 * (256 * mass m l (sc x) r)) bound
  rw [constant,scale,scale] at s
  rw [massSum]
  change m^l.length * 100 < S l (fun x => mass m l (sc x) r)
  rw [len] at s ⊢
  exact finish _ _ _ (Nat.pow_pos (by decide)) s
end Counting.Corr
#print axioms Counting.Corr.manyW
