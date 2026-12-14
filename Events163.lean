import HeadCount
namespace Counting.Boost
variable {α : Type} [DecidableEq α]
structure Counted (m : Nat) (l : List α) (f : Rank α → Bool) (n : Nat) : Prop where
  stable : ∀ x, x ∉ l → ∀ r i, f (put r x i) = f r
  size : l.Nodup → ∀ r, mass m l (fun a => (f a).toNat) r = n
theorem Counted.and {m n p : Nat} {l s : List α} {f g : Rank α → Bool}
    (h : Counted m l f n) (t : Counted m s g p) :
    Counted m (l++s) (fun r => f r && g r) (n*p) := by
  constructor
  · intro x a r i
    simp only [List.mem_append,not_or] at a
    rw [h.stable x a.1,t.stable x a.2]
  intro nd r
  obtain ⟨nl,ns,d⟩ := List.nodup_append.mp nd
  have e (a : Rank α) : mass m s (fun b => (f b && g b).toNat) a = p * (f a).toNat := by
    simp only [andMul]
    rw [factor m _ (fun b => (f b).toNat) (fun b => (g b).toNat)
      a (fun x hx r i => congrArg Bool.toNat (h.stable x
        (fun h => d x h x hx rfl) r i)),t.size ns,Nat.mul_comm]
  rw [massAppend,funext e,massScale,h.size nl,Nat.mul_comm]

theorem baseCounted (m k : Nat) (hk : k ≤ m) (mode : Mode) (gs : List (Group α)) :
    Counted m (gs.flatMap Group.cells) (test gs mode k) (prod m k mode (ns gs) (nl gs)) := by
  refine ⟨?_,groupProduct m k hk mode gs⟩
  intro x nx r i
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.mem_append,not_or] at nx
    simp only [test,List.all_cons,untouched g mode k x nx.1]
    rw [show (gs.all fun a => a.ok mode k (put r x i)) = _ from ih nx.2]
    rfl

def Chunk.fits (p : Chunk α) (a : Kind) :=
  p.first.box.isSome = a.big ∧ ns p.rest = a.small.val ∧ nl p.rest = 3-a.small.val
theorem chunkCounted (m k : Nat) (hk : k ≤ m) (mode : Mode) {p : Chunk α} {a : Kind}
    (fit : p.fits a) : Counted m p.cells (p.ok mode k) (portion m k mode a) := by
  constructor
  · intro x nx r i
    simp only [Chunk.cells,Chunk.items,List.flatMap_cons,List.mem_append,not_or] at nx
    have nz : p.first.mate ≠ x := fun e => nx.1 (by simp [Group.cells,e])
    have eq : high k (put r x i) p.first.mate = high k r p.first.mate := by simp [high,put,nz]
    rw [Chunk.ok,Chunk.ok,eq,untouched _ _ _ _ nx.1]
    have st (b) := (baseCounted m k hk b p.rest).stable x nx.2 r i
    unfold tailTest
    cases mode <;> simp only [st]
  · intro nd r
    rw [chunkCount m k hk mode p nd,fit.1,fit.2.1,fit.2.2]
    rfl

structure Scheme (α : Type) where
  base : List (Group α)
  x : Chunk α
  y : Chunk α
  z : Chunk α

def Scheme.cells (s : Scheme α) := (s.base.flatMap Group.cells) ++
  (s.x.cells ++ (s.y.cells ++ s.z.cells))
def Scheme.ok (s : Scheme α) (mode : Mode) (k : Nat) (r : Rank α) :=
  test s.base mode k r && (s.x.ok mode k r && (s.y.ok mode k r && s.z.ok mode k r))
structure Scheme.Fits (s : Scheme α) (a b c : Kind) : Prop where
  sh : ns s.base = 3
  lg : nl s.base = 0
  fx : s.x.fits a
  fy : s.y.fits b
  fz : s.z.fits c
  sum : a.count + b.count + c.count = 3

theorem schemeCounted (m k : Nat) (hk : k ≤ m) (mode : Mode) {s : Scheme α}
    {a b c : Kind} (fit : s.Fits a b c) :
    Counted m s.cells (s.ok mode k) (ways m k a b c mode) := by
  have t := baseCounted m k hk mode s.base
  simp only [prod,fit.sh,fit.lg,Nat.pow_zero,Nat.mul_one] at t
  exact t.and ((chunkCounted m k hk mode fit.fx).and
    ((chunkCounted m k hk mode fit.fy).and (chunkCounted m k hk mode fit.fz)))
end Counting.Boost
