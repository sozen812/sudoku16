import Upper163
import Restore157
namespace Sudoku173.Cross
open Counting Counting.Boost Counting.Corr Sudoku173.Improve
theorem coreND (gs : List (Group Cell)) (nd : (gs.flatMap Group.cells).Nodup) :
    (rows gs ++ mates gs).Nodup := by
  have sub (l : List (Group Cell)) : rows l ++ mates l ⊆ l.flatMap Group.cells := by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨g,m,rfl⟩ := List.mem_map.mp a
      exact List.mem_flatMap.mpr ⟨g,m,by simp [Group.cells]⟩
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp b
    exact List.mem_flatMap.mpr ⟨g,m,by simp [Group.cells]⟩
  induction gs with
  | nil => simp [rows,mates]
  | cons g l ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    have dis (x) (hx : x ∈ g.cells) : x ∉ rows l ++ mates l :=
      fun h => nd.2.2 _ hx _ (sub l h) rfl
    have r := dis g.row (by simp [Group.cells])
    have z := dis g.mate (by simp [Group.cells])
    have ne : g.row ≠ g.mate := by
      have a := nd.1
      simp [Group.cells] at a
      grind
    have t := ih nd.2.1
    simp only [List.mem_append,not_or,List.nodup_append] at r z t
    simp only [rows,mates,List.map_cons,List.nodup_append,List.nodup_cons,List.mem_cons] at *
    grind

variable {G : Board} (h : Legal G)
theorem side (x : Cell) : Side (plan h x) x := by
  have p : (flat (plan h x)).Perm (groups h x) := planPerm h x
  have nd := (List.nodup_cons.mp (ready h x).1).2
  rw [← flatCells] at nd
  refine ⟨ready h x,?_,?_,?_,?_,coreND _ nd,
    (p.countP_eq _).trans (counts h x).1,(p.countP_eq _).trans (counts h x).2⟩ <;>
    simp [plan,chunk,line,len3]

theorem rowInfo (x y : Cell) (m : y ∈ rows (flat (plan h x))) :
    y.1 = x.1 ∧ G y ≠ G x := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((planPerm h x).mem_iff.mp hg)
  have a := rs h x p
  exact ⟨a.1,fun e => diff h hp (a.2.symm.trans e)⟩
theorem mateInfo (x y : Cell) (m : y ∈ mates (flat (plan h x))) : G y = G x := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ((planPerm h x).mem_iff.mp hg)
  exact (zs h x p).2

def Near (x y : Cell) := y.1 = x.1 ∨ y.2 = x.2 ∨ box y = box x
theorem groupNear (x p y : Cell) (hp : p ∈ peers x) :
    y ∈ (group h x p).cells ↔ (Near x y ∧ G y = G p) ∨ y = Z h x p := by
  have a := rs h x p
  have b := cs h x p
  have c := (peer.mp hp).1
  have r (e : y.1 = x.1) (v : G y = G p) : y = R h x p :=
    h.row.unique _ _ (e.trans a.1.symm) (v.trans a.2.symm)
  have s (e : y.2 = x.2) (v : G y = G p) : y = C h x p :=
    h.col.unique _ _ (e.trans b.1.symm) (v.trans b.2.symm)
  have t (e : box y = box x) (v : G y = G p) : y = p :=
    h.blk.unique _ _ (e.trans c.symm) v
  unfold group Group.cells extra Near
  split <;> simp <;> grind

theorem neighborhood (x y : Cell) :
    y ∈ (plan h x).cells ↔ y ≠ x ∧ (Near x y ∨ G y = G x) := by
  constructor
  · intro m
    have ne : y ≠ x := fun e => (List.nodup_cons.mp (ready h x).1).1 (e ▸ m)
    obtain ⟨g,mg,u⟩ := List.mem_flatMap.mp ((cellPerm h x).mem_iff.mp m)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mg
    rcases (groupNear h x p y hp).mp u with e|rfl
    · exact ⟨ne,.inl e.1⟩
    exact ⟨ne,.inr (zs h x p).2⟩
  rintro ⟨ne,t⟩
  apply (cellPerm h x).mem_iff.mpr
  by_cases e : G y = G x
  · have nc : y.2 ≠ x.2 := fun eq => ne (h.col.unique _ _ eq e)
    let p := point h x y.2
    have hp : p ∈ peers x := by
      apply peer.mpr
      refine ⟨(pt h x y.2).1,?_⟩
      intro he
      have val := (pt h x y.2).2
      change G p = _ at val
      rw [he] at val
      have bad := congrArg Prod.snd (h.row.unique (x.1,y.2) x rfl val.symm)
      exact nc bad
    refine List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hp,?_⟩
    apply (groupNear h x p y hp).mpr
    right
    apply h.col.unique
    · exact ((zs h x p).1.trans (congrArg Prod.snd (rowPoint h x y.2))).symm
    exact e.trans (zs h x p).2.symm
  obtain ⟨p,hp,val⟩ := selectPeer h x (G y) e
  exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hp,
    (groupNear h x p y hp).mpr (.inl ⟨t.resolve_right e,val.symm⟩)⟩

def Naked (G : Board) (x : Cell) (k : Nat) (r : Rank Cell) :=
  ∀ v, v ≠ G x → ∃ y, Near x y ∧ G y = v ∧ k ≤ r y

theorem nakedIff (x : Cell) (k : Nat) (r : Rank Cell) :
    (plan h x).ok .naked k r = true ↔ Naked G x k r := by
  rw [flatNaked]
  unfold test
  have p : (flat (plan h x)).Perm (groups h x) := planPerm h x
  rw [p.all_eq,List.all_eq_true]
  constructor
  · intro a v ne
    obtain ⟨q,m,e⟩ := selectPeer h x v ne
    have b := a (group h x q) (List.mem_map_of_mem m)
    simp only [group,Group.ok,pass,Bool.or_eq_true,high] at b
    rcases b with (l|l)|l
    · exact ⟨_,.inl (rs h x q).1,(rs h x q).2.trans e,of_decide_eq_true l⟩
    · exact ⟨_,.inr (.inl (cs h x q).1),(cs h x q).2.trans e,of_decide_eq_true l⟩
    unfold extra at l
    split at l
    · contradiction
    exact ⟨_,.inr (.inr (peer.mp m).1),e,of_decide_eq_true l⟩
  intro hyp g mg
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mg
  obtain ⟨y,u,v,w⟩ := hyp _ (diff h m)
  have mem := (groupNear h x q y m).mpr (.inl ⟨u,v⟩)
  have nz : y ≠ Z h x q := fun e => diff h m (v.symm.trans ((congrArg G e).trans (zs h x q).2))
  cases eq : extra x q with
  | none =>
    simp [group,Group.cells,eq,nz] at mem
    rcases mem with rfl|rfl <;> simp [group,Group.ok,pass,high,w]
  | some z =>
    simp [group,Group.cells,eq,nz] at mem
    rcases mem with rfl|rfl|rfl <;> simp [group,Group.ok,pass,high,w,eq]
end Sudoku173.Cross
