import Wing154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
variable {G : Board} (h : Legal G)
noncomputable def rz (x : Cell) (t : Tag) := marker h x (true,rowKey (b x) t)
noncomputable def cz (x : Cell) (t : Tag) := marker h x (false,colKey (d x) t)
noncomputable def recipe (x : Cell) (t : Tag) : Pattern Cell :=
  ⟨upper h x t,lower h x t,neg h x t,wing h x (rz h x t),
    mirror (wing (trLegal h) x.swap (cz h x t).swap)⟩
theorem rwg (x : Cell) (t : Tag) : Wing (plan h x) x (rz h x t) (recipe h x t).r := by
  apply byRow
  · unfold rz; rw [(rowMark h x _).1]
  · exact markVal h x _
  · exact markNe h (coldKey (selectKeys (b x) (d x) t).1)
theorem cwg (x : Cell) (t : Tag) : Wing (dual h x) x (cz h x t) (recipe h x t).c := by
  apply byCol
  · unfold cz; rw [(colMark h x _).1]
  · exact markVal h x _
  · exact markNe h (coldKey (selectKeys (b x) (d x) t).2)
theorem valid (x : Cell) (t : Tag) : (recipe h x t).Valid (plan h x).cells (degree t) := by
  have q := keyLengths (b x) (d x) t
  refine ⟨degreeOk t,upperSub h x t,upperND h x t,?_,lowerGood h x t,?_,negGood h x t,
    smallNeg h x t,?_,wingGood h (.refl _) (rwg h x t) t,wingGood h (perm h x) (cwg h x t) t⟩
  · simpa only [recipe,upper,List.length_append,List.length_map] using q.1
  · simpa only [recipe,lower,List.length_map] using q.2.1
  · simpa only [recipe,neg,unforced,List.length_map] using q.2.2

theorem pinTrue {x : Cell} {t : Tag} {k : Nat} {r : Rank Cell} (p : (recipe h x t).ok k r)
    {y : Cell} (m : y ∈ upper h x t) : high k r y = true :=
  beq_iff_eq.mp ((List.all_eq_true.mp ((Bool.and_eq_true ..).mp p).1) y m)
theorem pinFalse {x : Cell} {t : Tag} {k : Nat} {r : Rank Cell} (p : (recipe h x t).ok k r)
    {l : Label} (m : l ∈ cold (b x) (d x) t) : high k r (marker h x l) = false :=
  beq_iff_eq.mp ((List.all_eq_true.mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp p).2).1)
    _ (List.mem_map_of_mem m))
theorem excludes {x : Cell} {t : Tag} {k : Nat} {r : Rank Cell} (p : (recipe h x t).ok k r) :
    triple (plan h x) (dual h x) k r = 0 := by
  have q := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp p).2).2
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at q
  have z := selectKeys (b x) (d x) t
  have a : (plan h x).ok .naked k r = false := Bool.eq_false_iff.mpr
    (fun e => Bool.false_ne_true (q.1.symm.trans (negHit h x t k r e)))
  have b' : (plan h x).ok .hidden k r = false := Bool.eq_false_iff.mpr
    (fun e => Bool.false_ne_true (q.2.1.symm.trans ((rwg h x t).hit k r e (pinFalse h p z.1))))
  have c : (dual h x).ok .hidden k r = false := Bool.eq_false_iff.mpr
    (fun e => Bool.false_ne_true (q.2.2.symm.trans ((cwg h x t).hit k r e (pinFalse h p z.2))))
  simp [triple,bit,join,a,b',c]

theorem exclusive (x : Cell) (k : Nat) :
    tags.Pairwise (fun i j => ∀ r, (recipe h x i).ok k r → (recipe h x j).ok k r → False) := by
  have no {i j : Tag} (e : (hot (b x) (d x) i).any (fun l => (cold (b x) (d x) j).contains l))
      {r : Rank Cell} (u : (recipe h x i).ok k r) (v : (recipe h x j).ok k r) : False := by
    obtain ⟨l,m,z⟩ := List.any_eq_true.mp e
    have a := pinTrue h u (y := marker h x l) (List.mem_append.mpr (.inl (List.mem_map_of_mem m)))
    exact Bool.false_ne_true ((pinFalse h v (List.contains_iff_mem.mp z)).symm.trans a)
  apply (tagsDis (b x) (d x)).imp
  intro i j e r p q
  exact ((Bool.or_eq_true ..).mp e).elim (fun z => no z p q) (fun z => no z q p)
end Sudoku173.Bonus
