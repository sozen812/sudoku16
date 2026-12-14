import Markers154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
theorem interiorND (i j : I) : (interior i j).Nodup := by revert i j; decide +kernel
theorem hotKey {x : Cell} {t : Tag} {l : Label} (m : l ∈ hot (b x) (d x) t) :
    l ∈ keys (b x) (d x) := (List.mem_filter.mp m).1
theorem coldKey {x : Cell} {t : Tag} {l : Label} (m : l ∈ cold (b x) (d x) t) :
    l ∈ keys (b x) (d x) := (List.mem_filter.mp m).1
theorem apart {i j : I} {t : Tag} {l : Label} (a : l ∈ hot i j t) (c : l ∈ cold i j t) : False := by
  simp [hot,cold] at a c
  exact Bool.false_ne_true (a.2.symm.trans c.2)
variable {G : Board} (h : Legal G)
noncomputable def upper (x : Cell) (t : Tag) :=
  (hot (b x) (d x) t).map (marker h x) ++ (core (b x) (d x) t).map (place x)
noncomputable def lower (x : Cell) (t : Tag) :=
  (cold (b x) (d x) t).map (marker h x)
theorem markND {x : Cell} {l : List Label} (nd : l.Nodup) (sub : l ⊆ keys (b x) (d x)) :
    (l.map (marker h x)).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have s : l ⊆ keys (b x) (d x) := fun {_} m => sub (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih n s⟩
    intro m
    obtain ⟨j,q,e⟩ := List.mem_map.mp m
    exact ne (markInj h (s q) (sub List.mem_cons_self) e ▸ q)
theorem upperND (x : Cell) (t : Tag) : (upper h x t).Nodup := by
  rw [upper,List.nodup_append]
  refine ⟨markND h ((keyNd _ _).filter _) (fun {_} m => hotKey m),
    List.Pairwise.map _ (fun _ _ n e => n (placeInj x e)) ((interiorND _ _).filter _),?_⟩
  intro y hy z hz e
  obtain ⟨l,m,rfl⟩ := List.mem_map.mp hy
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact markOut h (hotKey m) (by rw [e]; rfl)

theorem upperSub (x : Cell) (t : Tag) : upper h x t ⊆ (plan h x).cells := by
  intro y hy
  rcases List.mem_append.mp hy with m|m
  · obtain ⟨l,e,rfl⟩ := List.mem_map.mp m
    exact markCell h (hotKey e)
  obtain ⟨p,e,rfl⟩ := List.mem_map.mp m
  have z := peer.mp (inside x (List.mem_filter.mp e).1)
  exact (neighborhood h _ _).mpr ⟨z.2,.inl (.inr (.inr z.1))⟩

theorem lowerGood (x : Cell) (t : Tag) :
    GoodList (plan h x).cells (upper h x t) (lower h x t) := by
  constructor
  · intro y hy
    obtain ⟨l,e,rfl⟩ := List.mem_map.mp hy
    exact markCell h (coldKey e)
  · exact markND h ((keyNd _ _).filter _) (fun {_} m => coldKey m)
  intro y hy m
  obtain ⟨l,e,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp hy with z|z
  · obtain ⟨i,a,g⟩ := List.mem_map.mp z
    exact apart a (markInj h (hotKey a) (coldKey e) g ▸ e)
  obtain ⟨p,_,g⟩ := List.mem_map.mp z
  exact markOut h (coldKey e) (by rw [← g]; rfl)
end Sudoku173.Bonus
