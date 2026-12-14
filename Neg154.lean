import Pins154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
variable {G : Board} (h : Legal G)
noncomputable def support (x p : Cell) := [R h x p,C h x p] ++ (Sudoku173.extra x p).toList
theorem supportSub (x p : Cell) : support h x p ⊆ (group h x p).cells :=
  List.subset_append_left ..
theorem supportIff {x p y : Cell} (m : p ∈ peers x) :
    y ∈ support h x p ↔ Near x y ∧ G y = G p := by
  have r := rs h x p
  have c := cs h x p
  have t := (peer.mp m).1
  constructor
  · intro e
    unfold support Sudoku173.extra at e
    split at e <;> simp at e <;> unfold Near <;> grind
  rintro ⟨ny,g⟩
  have f := (groupNear h x p y m).mpr (.inl ⟨ny,g⟩)
  change y ∈ support h x p ++ [Z h x p] at f
  rcases List.mem_append.mp f with z|z
  · exact z
  have k := List.mem_singleton.mp z
  rw [k,(zs h x p).2] at g
  exact False.elim (diff h m g.symm)
theorem supportND (x : Cell) (l : List Cell) (nd : l.Nodup) (sub : l ⊆ peers x) :
    (l.flatMap (support h x)).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have a := sub (List.mem_cons_self ..)
    have s : l ⊆ peers x := fun {_} e => sub (List.mem_cons_of_mem _ e)
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    have f : (support h x p ++ [Z h x p]).Nodup := (List.nodup_cons.mp (localND h a)).2
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨(List.nodup_append.mp f).1,ih d s,?_⟩
    intro u hu v hv
    obtain ⟨q,m,n⟩ := List.mem_flatMap.mp hv
    exact disjoint h a (s m) (fun e => ne (e ▸ m)) u (supportSub h x p hu) v (supportSub h x q n)
def unforced (x : Cell) (t : Tag) := (free (b x) (d x) t).map (place x)
noncomputable def neg (x : Cell) (t : Tag) := (unforced x t).map (support h x)
theorem unforcedSub (x : Cell) (t : Tag) : unforced x t ⊆ peers x := by
  intro y hy
  obtain ⟨p,e,rfl⟩ := List.mem_map.mp hy
  exact inside x (List.mem_filter.mp e).1
theorem negGood (x : Cell) (t : Tag) :
    GoodList (plan h x).cells (upper h x t) (neg h x t).flatten := by
  change GoodList _ _ ((unforced x t).flatMap (support h x))
  have s := unforcedSub x t
  constructor
  · intro y hy
    obtain ⟨p,e,m⟩ := List.mem_flatMap.mp hy
    have a := (supportIff h (s e)).mp m
    apply (neighborhood h x y).mpr
    exact ⟨fun z => diff h (s e) (a.2.symm.trans (congrArg G z)),.inl a.1⟩
  · exact supportND h x _ (List.Pairwise.map _ (fun _ _ n e => n (placeInj x e))
      ((interiorND _ _).filter _)) s
  intro y hy m
  obtain ⟨p,e,f⟩ := List.mem_flatMap.mp m
  have a := ((supportIff h (s e)).mp f).2
  rcases List.mem_append.mp hy with z|z
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp z
    exact diff h (s e) (a.symm.trans (markVal h x l))
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp z
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
  have eq := placeInj x (p := i) (q := j) (h.blk.unique _ _ rfl a)
  subst j
  simp [core,free] at hi hj
  grind
theorem smallNeg (x : Cell) (t : Tag) : ∀ l ∈ neg h x t, l.length ≤ 3 := by
  intro l m
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  unfold support Sudoku173.extra
  split <;> simp
theorem negHit (x : Cell) (t : Tag) (k : Nat) (r : Rank Cell)
    (a : (plan h x).ok .naked k r) : allHit k (neg h x t) r := by
  apply List.all_eq_true.mpr
  intro l m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  have q := unforcedSub x t hp
  obtain ⟨y,n,g,u⟩ := (nakedIff h x k r).mp a (G p) (diff h q)
  exact List.any_eq_true.mpr ⟨y,(supportIff h q).mpr ⟨n,g⟩,decide_eq_true u⟩
end Sudoku173.Bonus
