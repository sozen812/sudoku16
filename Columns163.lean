import Upper173
import Restore163
namespace Sudoku173.Improve
open Counting Counting.Boost
def other3 (i : I) := (List.finRange 4).filter (fun j => j != i)
theorem mem3 (i j : I) : j ∈ other3 i ↔ j ≠ i := by simp [other3]
theorem len3 (i : I) : (other3 i).length = 3 := by revert i; decide
def w1 (i : I) : I := i+1
def w2 (i : I) : I := i+2
def w3 (i : I) : I := i+3
def line (w i : I) : List Q := (other3 i).map (Prod.mk w)
def full (w i : I) := (w,i) :: line w i
def cols (x : Q) (f : I → I) :=
  line x.1 x.2 ++ (full (w1 x.1) (f (w1 x.1)) ++
    (full (w2 x.1) (f (w2 x.1)) ++ full (w3 x.1) (f (w3 x.1))))
theorem lenCols (x : Q) (f : I → I) : (cols x f).length = 15 := by
  simp [cols,full,line,len3]
theorem colMem (x j : Q) (f : I → I) : j ∈ cols x f ↔ j ≠ x := by
  have fm (w i : I) : j ∈ full w i ↔ j.1 = w := by
    rcases j with ⟨a,b⟩
    simp [full,line,mem3]
    grind
  have t : ∀ a b : I, a = b ∨ a = w1 b ∨ a = w2 b ∨ a = w3 b := by decide
  have d : ∀ b : I, b ≠ w1 b ∧ b ≠ w2 b ∧ b ≠ w3 b := by decide
  have h := t j.1 x.1
  have q := d x.1
  simp only [cols,List.mem_append,fm]
  rcases x with ⟨u,v⟩
  rcases j with ⟨a,b⟩
  simp [line,mem3] at *
  grind

theorem permOfCover {α : Type} (l k : List α) (nk : k.Nodup)
    (sub : k ⊆ l) (len : l.length = k.length) : l.Perm k := by
  classical
  induction k generalizing l with
  | nil => simp at len; simp [len]
  | cons a k ih =>
    obtain ⟨na,n⟩ := List.nodup_cons.mp nk
    have m := sub (List.mem_cons_self ..)
    have s : k ⊆ l.erase a := by
      intro b mb
      exact (List.mem_erase_of_ne (show b ≠ a by intro h; subst b; contradiction)).mpr
        (sub (List.mem_cons_of_mem _ mb))
    have e := ih (l.erase a) n s (by simp [List.length_erase_of_mem m,len])
    exact (List.perm_cons_erase m).trans (.cons a e)

theorem fmPerm {α β : Type} (f : α → List β) {l k : List α} (p : l.Perm k) :
    (l.flatMap f).Perm (k.flatMap f) := by
  induction p with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih jh => exact ih.trans jh

variable {G : Board} (h : Legal G)
noncomputable def point (x : Cell) (j : Q) := Classical.choose (h.blk.find x (G (x.1,j)))
theorem pt (x : Cell) (j : Q) : box (point h x j) = box x ∧ G (point h x j) = G (x.1,j) :=
  Classical.choose_spec (h.blk.find x (G (x.1,j)))
theorem rowPoint (x : Cell) (j : Q) : R h x (point h x j) = (x.1,j) := by
  have r := rs h x (point h x j)
  exact h.row.unique _ _ r.1 (r.2.trans (pt h x j).2)
theorem pointPerm (x : Cell) (f : I → I) :
    ((cols x.2 f).map (point h x)).Perm (peers x) := by
  apply permOfCover _ _ (layout x).1
  · intro p hp
    apply List.mem_map.mpr
    refine ⟨_,(colMem _ _ _).mpr (rcNe h hp),?_⟩
    have e := pt h x (R h x p).2
    apply h.blk.unique _ _ (e.1.trans (peer.mp hp).1.symm)
    rw [e.2,← (rs h x p).1,Prod.eta,(rs h x p).2]
  rw [List.length_map,lenCols]
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  revert a b c d
  decide +kernel

noncomputable def anchor (x : Cell) (w : I) :=
  Classical.choose (h.blk.find (x.1,(w,0)) (G x))
theorem anchorSpec (x : Cell) (w : I) :
    box (anchor h x w) = (x.1.1,w) ∧ G (anchor h x w) = G x :=
  Classical.choose_spec (h.blk.find (x.1,(w,0)) (G x))
noncomputable def off (x : Cell) (w : I) := (anchor h x w).2.2
noncomputable def atCol (x : Cell) (j : Q) := group h x (point h x j)
noncomputable def chunk (x : Cell) (w : I) : Chunk Cell :=
  ⟨atCol h x (w,off h x w),(line w (off h x w)).map (atCol h x)⟩
noncomputable def plan (x : Cell) : Scheme Cell :=
  ⟨(line x.2.1 x.2.2).map (atCol h x),chunk h x (w1 x.2.1),
    chunk h x (w2 x.2.1),chunk h x (w3 x.2.1)⟩
def items (s : Scheme Cell) := s.base ++ (s.x.items ++ (s.y.items ++ s.z.items))
theorem planPerm (x : Cell) : (items (plan h x)).Perm (groups h x) := by
  have p := (pointPerm h x (off h x)).map (group h x)
  simp only [List.map_map,cols,List.map_append,full,List.map_cons] at p
  exact p
theorem cellPerm (x : Cell) :
    (plan h x).cells.Perm ((groups h x).flatMap Group.cells) := by
  have p := fmPerm Group.cells (planPerm h x)
  simp only [items,List.flatMap_append] at p
  exact p

theorem mateAnchor (x : Cell) (w : I) : (chunk h x w).first.mate = anchor h x w := by
  let j : Q := (w,off h x w)
  have z := zs h x (point h x j)
  have s := anchorSpec h x w
  apply h.col.unique
  · change (Z h x (point h x j)).2 = _
    rw [z.1,rowPoint]
    exact Prod.ext (congrArg Prod.snd s.1).symm rfl
  exact z.2.trans s.2.symm

theorem baseShort (x : Cell) : ns (plan h x).base = 3 ∧ nl (plan h x).base = 0 := by
  have e (g) (m : g ∈ (plan h x).base) : g.box = none := by
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mj
    have t := pt h x (x.2.1,i)
    have eq : point h x (x.2.1,i) = (x.1,(x.2.1,i)) := h.blk.unique _ _ t.1 t.2
    simp [atCol,group,eq,extra]
  have len : (plan h x).base.length = 3 := by simp [plan,line,len3]
  constructor
  · exact ((List.countP_eq_length (l := (plan h x).base) (p := fun g : Group Cell => g.box.isNone)).mpr
      (fun g m => by simp [e g m])).trans len
  unfold nl
  rw [List.countP_eq_zero]
  intro g m
  simp [e g m]
end Sudoku173.Improve
