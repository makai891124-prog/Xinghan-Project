import FifteenRecallUndo

/-!
总步数 k+r 已知时，老的 k 步按一个余数存，最近 r 步逐一存。精确状态数来自逐层剥离与逐号构造。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

def retain (n : Nat) : Nat → History → Nat
  | 0,w => small n w
  | _+1,[] => 0
  | r+1,b::w => 2*retain n r w + b.toNat

def size (n k r : Nat) := limit n k * 2^r

@[simp]
theorem size_zero (n k : Nat) : size n k 0 = limit n k := by simp [size]

theorem double (n k r : Nat) : size n k (r+1) = size n k r*2 := by
  rw [size,size,Nat.pow_succ,Nat.mul_assoc]

theorem register_eq (o : n%2=1) (a : w.length=k+r) (b : v.length=k+r) :
    Through n r w v ↔ retain n r w=retain n r v := by
  induction r generalizing w v with
  | zero => exact reduced o (a.trans b.symm)
  | succ r ih =>
    cases w <;> cases v <;> simp only [List.length_nil,List.length_cons] at a b
    all_goals try omega
    rename_i x w y v
    rw [step_split (by omega),ih (by omega) (by omega),retain,retain]
    cases x <;> cases y <;> simp <;> omega

theorem register_safe (p : 0<n) (a : w.length=k+r) :
    retain n r w < size n k r := by
  induction r generalizing w with
  | zero =>
    rw [retain,size_zero]
    have b := inside p w
    rwa [a] at b
  | succ r ih =>
    cases w <;> simp only [List.length_nil,List.length_cons] at a
    · omega
    rename_i x w
    have b := ih (w:=w) (by omega)
    rw [double,retain]
    cases x <;> simp <;> omega

def recordAt (k : Nat) : Nat → Nat → History
  | 0,i => atTime k i
  | r+1,i => decide (i%2=1)::recordAt k r (i/2)

theorem encodes (h : i<size n k r) :
    (recordAt k r i).length=k+r ∧ retain n r (recordAt k r i)=i := by
  induction r generalizing i with
  | zero =>
    rw [size_zero] at h
    exact exact_example h
  | succ r ih =>
    rw [double] at h
    obtain ⟨a,b⟩ := ih (i:=i/2) (by omega)
    rw [recordAt,List.length_cons,a,retain,b]
    by_cases e : i%2=1 <;> simp [e] <;> omega

theorem memory (o : n%2=1) (k r : Nat) :
    Optimum (lengthIs (k+r)) (Through n r) (size n k r) (retain n r) :=
  optimal (fun _ a => register_safe (by omega) a)
    (fun _ _ a b => register_eq o a b)
    (recordAt k r) (fun _ h => encodes h)

theorem full (o : n%2=1) (r : Nat) :
    Optimum (lengthIs r) (Through n r) (2^r) (retain n r) := by
  have z : limit n 0=1 := by unfold limit; omega
  simpa [size,z] using memory o 0 r

end Xinghan.Marked.Recall
