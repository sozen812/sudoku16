import Columns163
namespace Sudoku173.Improve
open Counting Counting.Boost
theorem sumCounts (l : List (Group Cell)) : ns l + nl l = l.length := by
  unfold ns nl
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : a.box <;> simp [e] <;> omega

theorem fitChunk (p : Chunk Cell) (len : p.rest.length = 3) :
    ∃ a, p.fits a ∧ ns p.items = a.count := by
  have h := sumCounts p.rest
  refine ⟨⟨p.first.box.isSome,⟨ns p.rest,by omega⟩⟩,⟨rfl,rfl,?_⟩,?_⟩
  · simp only; omega
  · unfold ns Chunk.items Kind.count
    cases e : p.first.box <;> simp [e,Nat.add_comm]

variable {G : Board} (h : Legal G)
theorem ready (x : Cell) : Ready (plan h x) x := by
  have p := cellPerm h x
  have c := counts h x
  refine ⟨(p.cons x).nodup_iff.mpr (nodup h x),?_,?_⟩
  · rw [p.length_eq,totalLength,c.1,c.2]
  have len (w) : (chunk h x w).rest.length = 3 := by simp [chunk,line,len3]
  obtain ⟨a,ax,ea⟩ := fitChunk _ (len (w1 x.2.1))
  obtain ⟨b,by',eb⟩ := fitChunk _ (len (w2 x.2.1))
  obtain ⟨d,dz,ed⟩ := fitChunk _ (len (w3 x.2.1))
  have bs := baseShort h x
  refine ⟨a,b,d,bs.1,bs.2,ax,by',dz,?_⟩
  have t : ns (items (plan h x)) = 6 := ((planPerm h x).countP_eq _).trans c.1
  have append (l k : List (Group Cell)) : ns (l++k) = ns l + ns k := List.countP_append
  simp only [items,append,bs.1] at t
  change 3 + (ns (chunk h x (w1 x.2.1)).items + (ns (chunk h x (w2 x.2.1)).items +
    ns (chunk h x (w3 x.2.1)).items)) = 6 at t
  omega
end Sudoku173.Improve
#print axioms Sudoku173.Improve.ready
