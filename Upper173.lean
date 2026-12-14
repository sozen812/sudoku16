import Disjoint
namespace Sudoku173
open Counting
variable {G : Board} (h : Legal G)

include h in
theorem selectPeer (x : Cell) (v : Q) (ne : v ≠ G x) : ∃ p ∈ peers x, G p = v := by
  obtain ⟨p,eq,val⟩ := h.blk.find x v
  exact ⟨p,peer.mpr ⟨eq,fun e => ne (val.symm.trans (congrArg G e))⟩,val⟩

theorem deduce (K : Board) (hk : Legal K) (a : Rank Cell) (x : Cell)
    (testOK : test (groups h x) .naked (a x+1) a = true ∨
      test (groups h x) .hidden (a x+1) a = true)
    (known : ∀ y, a x < a y → K y = G y) : K x = G x := by
  apply Classical.byContradiction
  intro ne
  rcases testOK with n|n
  · obtain ⟨p,hp,ep⟩ := selectPeer h x (K x) ne
    have t := List.all_eq_true.mp n _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simp only [group,Group.ok,pass,Bool.or_eq_true] at t
    rcases t with (r|c)|b
    · have r1 := rs h x p
      have e := hk.row.unique (R h x p) x r1.1
        ((known _ (of_decide_eq_true r)).trans (r1.2.trans ep))
      exact ne ((congrArg K e.symm).trans ((known _ (of_decide_eq_true r)).trans (congrArg G e)))
    · have c1 := cs h x p
      have e := hk.col.unique (C h x p) x c1.1
        ((known _ (of_decide_eq_true c)).trans (c1.2.trans ep))
      exact ne ((congrArg K e.symm).trans ((known _ (of_decide_eq_true c)).trans (congrArg G e)))
    · have highP : a x < a p := by
        unfold extra at b
        split at b
        · contradiction
        · exact of_decide_eq_true b
      exact (peer.mp hp).2 (hk.blk.unique p x (peer.mp hp).1 ((known p highP).trans ep))
  · obtain ⟨y,yr,yv⟩ := hk.row.find x (G x)
    have ny : G y ≠ G x := by
      intro e
      have eq := h.row.unique y x yr e
      exact ne ((congrArg K eq.symm).trans yv)
    obtain ⟨p,hp,ep⟩ := selectPeer h x (G y) ny
    have t := List.all_eq_true.mp n _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have r := rs h x p
    have ry := h.row.unique (R h x p) y (r.1.trans yr.symm) (r.2.trans ep)
    have z := zs h x p
    simp only [group,Group.ok,pass,Bool.or_eq_true] at t
    rcases t with hr|hz
    · rw [ry] at hr
      exact ny ((known y (of_decide_eq_true hr)).symm.trans yv)
    · have eq := hk.col.unique (Z h x p) y (z.1.trans (congrArg Prod.snd ry))
        ((known _ (of_decide_eq_true hz)).trans (z.2.trans yv.symm))
      exact ny ((congrArg G eq.symm).trans z.2)

set_option maxRecDepth 4096 in
theorem upper173 (G : Board) (valid : Legal G) :
    ∃ H : List Cell, H.length ≤ 173 ∧ ∀ K, Legal K → (∀ x ∈ H, K x = G x) → K = G :=
  defining allCells (by decide) every (groups valid) (nodup valid)
    (fun x => (counts valid x).1) (fun x => (counts valid x).2) G Legal (deduce valid)

#print axioms upper173
end Sudoku173
