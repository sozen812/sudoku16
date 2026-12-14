import Groups
import Average
namespace Counting
variable {α : Type} [DecidableEq α]
theorem massAppend (m : Nat) (l k : List α) (f : Rank α → Nat) (r : Rank α) :
    mass m (l ++ k) f r = mass m l (mass m k f) r := by simp [mass,List.foldr_append]

theorem factor (m : Nat) (l : List α) (h f : Rank α → Nat) (r : Rank α)
    (inv : ∀ x ∈ l, ∀ a i, h (put a x i) = h a) :
    mass m l (fun a => h a * f a) r = h r * mass m l f r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    have e := inv x (by simp)
    have t := fun a => ih a (fun y hy => inv y (by simp [hy]))
    simp only [step,t,e,scale]

theorem untouched (g : Group α) (mode : Mode) (k : Nat) (x : α) (h : x ∉ g.cells)
    (a : Rank α) (i : Nat) : g.ok mode k (put a x i) = g.ok mode k a := by
  rcases g with ⟨u,v,_|w,z⟩ <;> simp [Group.cells] at h
  · obtain ⟨hu,hv,hz⟩ := h
    simp [Group.ok,high,put,Ne.symm hu,Ne.symm hv,Ne.symm hz]
  · obtain ⟨hu,hv,hw,hz⟩ := h
    simp [Group.ok,high,put,Ne.symm hu,Ne.symm hv,Ne.symm hw,Ne.symm hz]

def test (gs : List (Group α)) (mode : Mode) (k : Nat) (r : Rank α) :=
  gs.all fun g => g.ok mode k r
def ns (gs : List (Group α)) := gs.countP fun g => g.box.isNone
def nl (gs : List (Group α)) := gs.countP fun g => g.box.isSome

theorem andMul : ∀ a b : Bool, (a && b).toNat = a.toNat * b.toNat := by decide

theorem groupProduct (m k : Nat) (hk : k ≤ m) (mode : Mode)
    (gs : List (Group α)) (nd : (gs.flatMap Group.cells).Nodup) (r : Rank α) :
    mass m (gs.flatMap Group.cells) (fun a => (test gs mode k a).toNat) r =
      short m k mode ^ ns gs * long m k mode ^ nl gs := by
  induction gs generalizing r with
  | nil => simp [test,ns,nl]
  | cons g gs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨ng,nt,d⟩ := nd
    have e (a : Rank α) :
        mass m (gs.flatMap Group.cells)
          (fun b => (test (g::gs) mode k b).toNat) a =
          (short m k mode ^ ns gs * long m k mode ^ nl gs) * (g.ok mode k a).toNat := by
      simp only [test,List.all_cons,andMul]
      change mass m _ (fun b => (g.ok mode k b).toNat * (test gs mode k b).toNat) a = _
      rw [factor m _ (fun b => (g.ok mode k b).toNat) (fun b => (test gs mode k b).toNat)
        a (fun x hx r i => congrArg Bool.toNat (untouched g mode k x
          (fun h => d x h x hx rfl) r i)),ih nt,Nat.mul_comm]
    rw [List.flatMap_cons,massAppend,funext e,massScale,groupCount m k hk mode g ng]
    unfold ns nl Group.ways
    cases h : g.box <;> simp [h,Nat.pow_succ] <;> ac_rfl

omit [DecidableEq α] in
theorem totalLength (gs : List (Group α)) :
    (gs.flatMap Group.cells).length = 3*ns gs + 4*nl gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    unfold ns nl Group.cells
    cases h : g.box <;> simp [h] <;> omega

omit [DecidableEq α] in
theorem testBoth (gs : List (Group α)) (k : Nat) (a : Rank α) :
    test gs .both k a = (test gs .naked k a && test gs .hidden k a) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (_ && test gs .both k a) = ((_ && test gs .naked k a) && (_ && test gs .hidden k a))
    rw [ih]
    simp only [Group.ok,pass]
    ac_rfl

def eitherTest (gs : List (Group α)) (k : Nat) (a : Rank α) :=
  (test gs .naked k a || test gs .hidden k a).toNat

theorem unionCount (m k : Nat) (hk : k ≤ m) (gs : List (Group α))
    (nd : (gs.flatMap Group.cells).Nodup) (hs : ns gs = 6) (hl : nl gs = 9) (r : Rank α) :
    mass m (gs.flatMap Group.cells) (eitherTest gs k) r = unionWins m k := by
  have e : (fun a => eitherTest gs k a + (test gs .both k a).toNat) =
      (fun a => (test gs .naked k a).toNat + (test gs .hidden k a).toNat) := by
    funext a
    rw [testBoth,eitherTest]
    cases test gs .naked k a <;> cases test gs .hidden k a <;> rfl
  have q := congrArg (fun f => mass m (gs.flatMap Group.cells) f r) e
  simp only [massPlus,groupProduct m k hk _ gs nd,hs,hl] at q
  unfold unionWins wins
  omega

theorem freeze (m : Nat) (l : List α) (x : α) (nx : x ∉ l) (f : Nat → Rank α → Nat)
    (r : Rank α) :
    mass m l (fun a => f (a x) a) r = mass m l (f (r x)) r := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    simp at nx
    rw [step,step]
    apply cong
    intro i _
    rw [ih nx.2,other _ (Ne.symm (Ne.symm nx.1))]

def score (m : Nat) (gs : List (Group α)) (x : α) (a : Rank α) :=
  if a x < m then eitherTest gs (a x+1) a else 0

theorem scoreCount (m : Nat) (gs : List (Group α)) (x : α)
    (nd : (x :: gs.flatMap Group.cells).Nodup) (hs : ns gs = 6) (hl : nl gs = 9)
    (r : Rank α) :
    mass m (x :: gs.flatMap Group.cells) (score m gs x) r = target m := by
  rw [step,target]
  apply cong
  intro i hi
  have lt := List.mem_range.mp hi
  obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
  unfold score
  rw [freeze m _ x nx (fun j a => if j < m then eitherTest gs (j+1) a else 0)]
  simp only [same,lt,↓reduceIte]
  exact unionCount m _ lt gs d hs hl _

theorem many {l : List α} (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs : α → List (Group α))
    (nd : ∀ x, (x :: (gs x).flatMap Group.cells).Nodup)
    (hs : ∀ x, ns (gs x) = 6) (hl : ∀ x, nl (gs x) = 9) :
    ∃ a, 82 < S l (fun x => score 2048 (gs x) x a) := by
  refine globalBound 2048 (by decide) l len (fun x => x :: (gs x).flatMap Group.cells)
    (fun a x => score 2048 (gs x) x a) _ enough (fun _ _ {_} _ => all _) ?_ ?_
  · intro x _
    simp only [List.length_cons,totalLength,hs,hl]
  · intro x _ r
    exact Nat.le_of_eq (scoreCount _ _ _ (nd x) (hs x) (hl x) r).symm

#print axioms scoreCount
#print axioms many
end Counting
