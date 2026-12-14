import Geometry
namespace Sudoku173
open Counting
variable {G : Board} (h : Legal G)
include h in
theorem diff {x p : Cell} (hp : p ∈ peers x) : G p ≠ G x :=
  fun e => (peer.mp hp).2 (h.blk.unique _ _ (peer.mp hp).1 e)

theorem rcNe {x p : Cell} (hp : p ∈ peers x) : (R h x p).2 ≠ x.2 := by
  intro e
  have b : R h x p = x := Prod.ext (rs h x p).1 e
  exact diff h hp ((rs h x p).2.symm.trans (congrArg G b))

theorem localND {x p : Cell} (hp : p ∈ peers x) :
    (x :: (group h x p).cells).Nodup := by
  have r := rs h x p
  have c := cs h x p
  have z := zs h x p
  have d := diff h hp
  have n := rcNe h hp
  unfold group Group.cells extra
  split <;> simp <;> grind

theorem member {x p y : Cell} (hy : y ∈ (group h x p).cells) :
    G y = G p ∨ y = Z h x p := by
  have r := rs h x p
  have c := cs h x p
  unfold group Group.cells extra at hy
  split at hy <;> simp at hy <;> grind

theorem disjoint {x p q : Cell} (hp : p ∈ peers x) (hq : q ∈ peers x) (ne : p ≠ q)
    (u : Cell) (hu : u ∈ (group h x p).cells)
    (v : Cell) (hv : v ∈ (group h x q).cells) : u ≠ v := by
  have d := diff h hp
  have e := diff h hq
  have a := zs h x p
  have b := zs h x q
  have f : G p ≠ G q := fun m => ne (h.blk.unique _ _
    ((peer.mp hp).1.trans (peer.mp hq).1.symm) m)
  have g : Z h x p ≠ Z h x q := by
    intro eq
    have r := rs h x p
    have s := rs h x q
    have t : R h x p = R h x q := Prod.ext (r.1.trans s.1.symm) (by grind)
    grind
  have l := member h hu
  have k := member h hv
  grind

theorem nodup (x : Cell) : (x :: (groups h x).flatMap Group.cells).Nodup := by
  have main (l : List Cell) (d : l.Nodup) (sub : l ⊆ peers x) :
      (x :: (l.map (group h x)).flatMap Group.cells).Nodup := by
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨np,dl⟩ := List.nodup_cons.mp d
      have hp := sub (List.mem_cons_self ..)
      obtain ⟨nx,dp⟩ := List.nodup_cons.mp (localND h hp)
      obtain ⟨ny,dt⟩ := List.nodup_cons.mp (ih dl (fun {_} m => sub (List.mem_cons_of_mem _ m)))
      rw [List.map_cons,List.flatMap_cons,List.nodup_cons,List.nodup_append]
      refine ⟨fun e => (List.mem_append.mp e).elim nx ny,dp,dt,?_⟩
      intro u hu v hv
      obtain ⟨a,m,t⟩ := List.mem_flatMap.mp hv
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      exact disjoint h hp (sub (List.mem_cons_of_mem _ mq)) (fun eq => np (eq.symm ▸ mq)) u hu v t
  exact main _ (layout x).1 (fun {_} e => e)
