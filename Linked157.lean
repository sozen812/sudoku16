import Monotone157
namespace Counting.Corr
open Boost
variable {α : Type}
structure Side (s : Scheme α) (x : α) : Prop where
  ready : Ready s x
  base : s.base.length = 3
  a : s.x.rest.length = 3
  b : s.y.rest.length = 3
  c : s.z.rest.length = 3
  nd : (rows (flat s) ++ mates (flat s)).Nodup
  sh : ns (flat s) = 6
  lg : nl (flat s) = 9
structure Linked (s t : Scheme α) (x : α) : Prop where
  fst : Side s x
  snd : Side t x
  perm : t.cells.Perm s.cells
  sameA : ∀ k, s.ok .naked k = t.ok .naked k
  dis : ∀ y ∈ rows (flat s), y ∉ rows (flat t)
  vz : ∀ y ∈ rows (flat t), y ∉ mates (flat s)
  lw : ∀ y ∈ rows (flat s), y ∉ mates (flat t)
variable {s t : Scheme α} {x : α}
theorem Side.len (h : Side s x) : (flat s).length = 15 := by
  simp [flat,Chunk.items,h.base,h.a,h.b,h.c]
theorem rowSub (s : Scheme α) : rows (flat s) ⊆ s.cells := by
  intro y e
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp e
  rw [← flatCells]
  exact List.mem_flatMap.mpr ⟨_,m,by simp [Group.cells]⟩
theorem mateSub (s : Scheme α) : mates (flat s) ⊆ s.cells := by
  intro y e
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp e
  rw [← flatCells]
  exact List.mem_flatMap.mpr ⟨_,m,by simp [Group.cells]⟩
def triple (s t : Scheme α) (k : Nat) :=
  bit (join (s.ok .naked k) (join (s.ok .hidden k) (t.ok .hidden k)))
variable [DecidableEq α]
theorem chargeStep (h : Linked s t x) (m k : Nat) (pos : 0 < m) (hk : k ≤ m) (r : Rank α) :
    (mass m s.cells (either s k) r + mass m t.cells (either t k) r) * D m ≤
    mass m s.cells (triple s t k) r * D m + penalty m k := by
  have a := h.fst
  have b := h.snd
  have lim := intersection m k pos
    (f := s.ok .hidden k) (g := t.ok .hidden k)
    (schemeMom m k hk s a.base a.a a.b a.c) (schemeMom m k hk t b.base b.a b.b b.c)
    a.nd b.nd a.ready.2.1 (mateSub s) (fun {_} e => h.perm.mem_iff.mp (mateSub t e))
    (by intro y e; exact (List.mem_append.mp e).elim (fun z => rowSub s z) (fun z => h.perm.mem_iff.mp (rowSub t z)))
    (by simp [rows,a.len]) (by simp [rows,b.len]) (by simp [mates,a.len]) (by simp [mates,b.len])
    h.dis h.vz h.lw r
  have up : Up (s.ok .naked k) := by rw [flatNaked]; exact testUp _ _ _
  have q := unionBound m s.cells a.ready.2.1 r (s.ok .naked k) (s.ok .hidden k)
    (t.ok .hidden k) up.inc ((hiddenUp s k).and (hiddenUp t k)).inc k lim
  have count : mass m s.cells (bit (s.ok .naked k)) r = wins m k .naked := by
    have nd := (List.nodup_cons.mp a.ready.1).2
    rw [← flatCells] at nd
    rw [flatNaked,← flatCells]
    unfold bit
    rw [groupProduct m k hk _ _ nd,a.sh,a.lg]
    rfl
  rw [count] at q
  rw [massPerm m h.perm]
  have eq : bit (join (s.ok .naked k) (t.ok .hidden k)) = either t k := by rw [h.sameA]; rfl
  rw [eq] at q
  exact q
end Counting.Corr
