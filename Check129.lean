import Upper154
namespace Bounds16
open Sudoku173

def Defines (G : Board) (L : List Cell) :=
  ∀ K, Legal K → (∀ x ∈ L, K x = G x) → K = G

def InjectiveUnits (G : Board) :=
  (∀ x y : Cell, x.1 = y.1 → G x = G y → x = y) ∧
  (∀ x y : Cell, x.2 = y.2 → G x = G y → x = y) ∧
  (∀ x y : Cell, box x = box y → G x = G y → x = y)

theorem inQ (v : Q) : v ∈ coords := by rcases v with ⟨i,j⟩; revert i j; decide

theorem fullUnit (G : Board) (u : Cell → Q) (e : Cell → Q → Cell)
    (a : ∀ x v, u (e x v) = u x)
    (b : ∀ x v w, e x v = e x w → v = w)
    (h : ∀ x y, u x = u y → G x = G y → x = y) : UnitOK G u := by
  refine ⟨?_,h⟩
  intro x v
  have nd : (coords.map (fun i => G (e x i))).Nodup :=
    List.Pairwise.map _ (fun i j ne eq => ne (b x i j (h _ _ ((a x i).trans (a x j).symm) eq)))
      (show coords.Nodup by decide)
  have p := Improve.permOfCover coords _ nd (fun {_} _ => inQ _) (by simp)
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (p.mem_iff.mp (inQ v))
  exact ⟨_,a x i,hi⟩

theorem legalOf {G : Board} (h : InjectiveUnits G) : Legal G := by
  refine ⟨fullUnit G _ (fun x v => (x.1,v)) (by intros; rfl)
    (fun _ _ _ e => congrArg Prod.snd e) h.1,
    fullUnit G _ (fun x v => (v,x.2)) (by intros; rfl)
    (fun _ _ _ e => congrArg Prod.fst e) h.2.1,
    fullUnit G _ Bonus.place (by intros; rfl) (fun x _ _ => Bonus.placeInj x) h.2.2⟩

end Bounds16
namespace Examples16
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000
open Sudoku173 Bounds16
def conflicts (G : Board) (L : List Cell) (x : Cell) (v : Q) : Bool :=
  L.any fun y =>
    ((y == x) && G y != v) ||
    (y != x && G y == v && (y.1 == x.1 || y.2 == x.2 || box y == box x))

def Matches (G K : Board) (L : List Cell) := ∀ x ∈ L, K x = G x

theorem possible {G K : Board} {L : List Cell} (ok : Legal K) (a : Matches G K L) (x : Cell) :
    conflicts G L x (K x) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨y,m,q⟩ := List.any_eq_true.mp e
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at q
  rcases q with ⟨rfl,h⟩|⟨⟨n,p⟩,u⟩
  · exact h (a _ m).symm
  have v := (a _ m).trans p
  apply n
  rcases u with (r|c)|b
  · exact ok.row.unique _ _ r v
  · exact ok.col.unique _ _ c v
  · exact ok.blk.unique _ _ b v

def direction (d : Nat) (x : Cell) := if d = 1 then x.1 else if d = 2 then x.2 else box x
theorem legalDir {K : Board} (ok : Legal K) (d : Nat) : UnitOK K (direction d) := by
  by_cases r : d = 1
  · subst d; exact ok.row
  by_cases c : d = 2
  · subst d; exact ok.col
  have q : direction d = box := by funext x; simp [direction,r,c]
  rw [q]; exact ok.blk

def forced (G : Board) (L : List Cell) (x : Cell) (d : Nat) :=
  if d = 0 then coords.all fun v => v == G x || conflicts G L x v
  else allCells.all fun y =>
    direction d y != direction d x || y == x || conflicts G L y (G x)

theorem correct {G K : Board} {L : List Cell} (ok : Legal K) (a : Matches G K L)
    {x : Cell} {d : Nat} (p : forced G L x d) : K x = G x := by
  unfold forced at p
  split at p
  · have q := List.all_eq_true.mp p (K x) (inQ _)
    simpa [possible ok a] using q
  obtain ⟨y,e,v⟩ := (legalDir ok d).find x (G x)
  have q := List.all_eq_true.mp p y (every _)
  have un := possible ok a y
  rw [v] at un
  have z : y = x := by simpa [e,un] using q
  exact z ▸ v

def check (G : Board) : List Cell → List (Cell × Nat) → Bool
  | l,[] => allCells.all fun x => l.contains x
  | l,(x,d)::s => forced G l x d && check G (x::l) s
theorem sound (G : Board) (l : List Cell) (s : List (Cell × Nat)) (p : check G l s) : Defines G l := by
  intro K ok a
  induction s generalizing l with
  | nil =>
    funext x
    exact a x (List.contains_iff_mem.mp (List.all_eq_true.mp p x (every x)))
  | cons z s ih =>
    rcases z with ⟨x,d⟩
    obtain ⟨f,q⟩ := (Bool.and_eq_true ..).mp p
    apply ih _ q
    intro y m
    rcases List.mem_cons.mp m with e|e
    · subst y; exact correct ok a f
    · exact a _ e

def coord (n : Nat) : Q := (⟨n/4%4,by omega⟩,⟨n%4,by omega⟩)
def loc (n : Nat) : Cell := (coord (n/16),coord n)
def moves (l : List Nat) := l.map fun n => (loc (n/4),n%4)
def unitCheck (K : Board) (x y : Cell) : Bool := x == y || K x != K y
def tests (K : Board) : Bool := allCells.all fun x => coords.all fun v =>
  unitCheck K x (x.1,v) && unitCheck K x (v,x.2) && unitCheck K x (Bonus.place x v)
theorem unitCheckEq {K : Board} {x y : Cell} (p : unitCheck K x y) (e : K x = K y) : x = y := by
  simpa [unitCheck,e] using p
theorem legalTest (K : Board) (ok : tests K) : Legal K := by
  have q (x : Cell) (v : Q) := List.all_eq_true.mp (List.all_eq_true.mp ok x (every x)) v (inQ v)
  simp only [Bool.and_eq_true] at q
  apply legalOf
  refine ⟨?_,?_,?_⟩
  · intro x y u
    have a := (q x y.2).1.1
    rw [u] at a
    exact unitCheckEq a
  · intro x y u
    have a := (q x y.1).1.2
    rw [u] at a
    exact unitCheckEq a
  · intro x y u
    have a := (q x (y.1.2,y.2.2)).2
    have r := congrArg Prod.fst u
    have c := congrArg Prod.snd u
    have e : Bonus.place x (y.1.2,y.2.2) = y := Prod.ext (Prod.ext r rfl) (Prod.ext c rfl)
    rw [e] at a
    exact unitCheckEq a

def Necessary (G : Board) (l : List Cell) :=
  ∀ x ∈ l, ∃ K, Legal K ∧ K x ≠ G x ∧ ∀ y ∈ l, y ≠ x → K y = G y


def xorGrid (x : Cell) : Q := coord (4*(x.1.1.val ^^^ x.2.2.val) + (x.1.2.val ^^^ x.2.1.val))
theorem xorLegal : Legal xorGrid := legalTest _ (by decide +kernel)
end Examples16
