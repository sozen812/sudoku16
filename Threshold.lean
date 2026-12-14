import Mass
namespace Counting
theorem splitSum (m k : Nat) (hk : k ≤ m) (a b : Nat) :
    S (List.range m) (fun i => if i < k then a else b) = k*a + (m-k)*b := by
  induction m with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases hn : k ≤ n
    case neg =>
     have e : k = n+1 := by omega
     subst k

     have h : S (List.range (n+1)) (fun i => if i < (n+1) then a else b) =
         S (List.range (n+1)) (fun _ => a) := by
       apply cong
       intro i hi
       simp [List.mem_range.mp hi]
     rw [h,constant,List.length_range]; simp
    specialize ih hn
    unfold S at *
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      ite_eq_right (Nat.not_lt.mpr hn)]
    rw [show n+1-k = n-k+1 by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

def branch (m k : Nat) (f : Bool → Nat) := k*f false + (m-k)*f true

theorem branchSum (m k : Nat) (hk : k ≤ m) (f : Bool → Nat) :
    S (List.range m) (fun i => f (decide (k ≤ i))) = branch m k f := by
  unfold branch
  rw [← splitSum m k hk]
  apply cong
  intro x _
  by_cases h : x < k
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_gt h]

inductive Mode where | naked | hidden | both
def pass (mode : Mode) (r c b z : Bool) : Bool :=
  match mode with
  | .naked => r || c || b
  | .hidden => r || z
  | .both => (r || c || b) && (r || z)

def short (m k : Nat) (mode : Mode) :=
  branch m k fun r => branch m k fun c => branch m k fun z =>
    (pass mode r c false z).toNat

def long (m k : Nat) (mode : Mode) :=
  branch m k fun r => branch m k fun c => branch m k fun b => branch m k fun z =>
    (pass mode r c b z).toNat

def wins (m k : Nat) (mode : Mode) := (short m k mode)^6 * (long m k mode)^9
def unionWins (m k : Nat) := wins m k .naked + wins m k .hidden - wins m k .both
def target (m : Nat) := S (List.range m) fun i => unionWins m (i+1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem enough : 82 * 2048^55 < 256 * target 2048 := by decide +kernel
#print axioms enough
end Counting
