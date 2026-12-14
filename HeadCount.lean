import Boost
namespace Counting.Boost
variable {α : Type} [DecidableEq α]
def headTest (g : Group α) (mode : Mode) (k : Nat) (flag : Bool) (r : Rank α) :=
  localPass mode flag (high k r g.row) (high k r g.col)
    (g.box.any (high k r)) (high k r g.mate)
theorem headCount (m k : Nat) (hk : k ≤ m) (mode : Mode)
    (flag : Bool) (g : Group α) (nd : g.cells.Nodup) (r : Rank α) :
    mass m g.cells (fun a => (headTest g mode k flag a).toNat) r = headWays m k mode flag g.box.isSome := by
  rcases g with ⟨x,y,_|b,z⟩
  · simp [Group.cells] at nd
    obtain ⟨⟨xy,xz⟩,yz⟩ := nd
    simp only [Group.cells,headTest,headWays,Option.toList,List.append_nil,
      List.cons_append,List.nil_append,step,zeroMass,high,Option.any,
      other _ xy,other _ xz,other _ yz,same]
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, headShort, ← branchSum m k hk]
  · simp [Group.cells] at nd
    obtain ⟨⟨xy,xb,xz⟩,⟨yb,yz⟩,bz⟩ := nd
    simp only [Group.cells,headTest,headWays,Option.toList,
      List.cons_append,List.nil_append,step,zeroMass,high,Option.any,
      other _ xy,other _ xz,other _ yz,other _ xb,other _ yb,other _ bz,same]
    simp only [Option.isSome, ↓reduceIte, headLong, ← branchSum m k hk]



def tailTest (gs : List (Group α)) (mode : Mode) (k : Nat) (flag : Bool) (r : Rank α) :=
  if flag then match mode with
    | .hidden => true
    | _ => test gs .naked k r
  else test gs mode k r

theorem tailCount (m k : Nat) (hk : k ≤ m) (mode : Mode) (flag : Bool)
    (gs : List (Group α)) (nd : (gs.flatMap Group.cells).Nodup) (r : Rank α) :
    mass m (gs.flatMap Group.cells) (fun a => (tailTest gs mode k flag a).toNat) r =
      tailWays m k mode flag (ns gs) (nl gs) := by
  cases flag
  · exact groupProduct m k hk _ _ nd _
  cases mode
  · exact groupProduct m k hk .naked _ nd _
  · change mass m _ (fun _ => 1) r = m^(3*ns gs+4*nl gs)
    rw [massConst,totalLength,Nat.mul_one]
  · exact groupProduct m k hk .naked _ nd _

theorem headInv (g : Group α) (mode : Mode) (k : Nat) (flag : Bool)
    (x : α) (h : x ∉ g.cells) (a : Rank α) (i : Nat) :
    headTest g mode k flag (put a x i) = headTest g mode k flag a := by
  have nz : g.mate ≠ x := fun e => h (by simp [Group.cells,e])
  change ((high k (put a x i) g.mate == flag) && g.ok mode k (put a x i)) =
    ((high k a g.mate == flag) && g.ok mode k a)
  rw [untouched g mode k x h]
  simp [high,put,nz]

structure Chunk (α : Type) where
  first : Group α
  rest : List (Group α)
def Chunk.items (p : Chunk α) := p.first :: p.rest
def Chunk.cells (p : Chunk α) := p.items.flatMap Group.cells
def Chunk.piece (p : Chunk α) (mode : Mode) (k : Nat) (flag : Bool) (r : Rank α) :=
  headTest p.first mode k flag r && tailTest p.rest mode k flag r
def Chunk.ok (p : Chunk α) (mode : Mode) (k : Nat) (r : Rank α) :=
  p.first.ok mode k r && tailTest p.rest mode k (high k r p.first.mate) r

theorem pieceCount (m k : Nat) (hk : k ≤ m) (mode : Mode) (flag : Bool)
    (p : Chunk α) (nd : p.cells.Nodup) (r : Rank α) :
    mass m p.cells (fun a => (p.piece mode k flag a).toNat) r =
      headWays m k mode flag p.first.box.isSome *
        tailWays m k mode flag (ns p.rest) (nl p.rest) := by
  unfold Chunk.cells Chunk.items at nd ⊢
  rw [List.flatMap_cons,List.nodup_append] at nd
  obtain ⟨ng,nt,d⟩ := nd
  have e (a : Rank α) :
      mass m (p.rest.flatMap Group.cells) (fun b => (p.piece mode k flag b).toNat) a =
        tailWays m k mode flag (ns p.rest) (nl p.rest) * (headTest p.first mode k flag a).toNat := by
    simp only [Chunk.piece,andMul]
    rw [factor m _ (fun b => (headTest p.first mode k flag b).toNat)
      (fun b => (tailTest p.rest mode k flag b).toNat)
      a (fun x hx r i => congrArg Bool.toNat (headInv p.first mode k flag x
        (fun h => d x h x hx rfl) r i)),tailCount m k hk mode flag _ nt,Nat.mul_comm]
  rw [List.flatMap_cons,massAppend,funext e,massScale,headCount m k hk mode flag _ ng,Nat.mul_comm]

theorem chunkCount (m k : Nat) (hk : k ≤ m) (mode : Mode)
    (p : Chunk α) (nd : p.cells.Nodup) (r : Rank α) :
    mass m p.cells (fun a => (p.ok mode k a).toNat) r =
      part m k mode p.first.box.isSome (ns p.rest) (nl p.rest) := by
  have e : (fun a => (p.ok mode k a).toNat) =
      (fun a => (p.piece mode k true a).toNat + (p.piece mode k false a).toNat) := by
    funext a
    have t (b) : p.piece mode k b a =
        ((high k a p.first.mate == b) && p.first.ok mode k a && tailTest p.rest mode k b a) := rfl
    rw [t,t,Chunk.ok]
    cases high k a p.first.mate <;> simp
  rw [e,massPlus,pieceCount m k hk mode true p nd,pieceCount m k hk mode false p nd]
  rfl
end Counting.Boost
#print axioms Counting.Boost.chunkCount
