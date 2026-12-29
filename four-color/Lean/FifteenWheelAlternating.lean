import FifteenWheelTrace

/-!
每处一点时，两种回返相消。否则，忽略只放一点的位置，余下必须是零点和两点严格交替的闭路。
-/
namespace Xinghan.Marked.Wheel

open Q

def strip (ds : List Nat) := ds.filter (fun x => x != 1)

theorem ignore_ones (ds : List Nat) (i j : Bool) : walk (strip ds) i j=walk ds i j := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    unfold strip at *
    rw [List.filter_cons]
    by_cases h : d=1
    · subst d
      cases i <;> simp [walk,ih]
    simp only [bne_iff_ne,ne_eq,h,not_false_eq_true,↓reduceIte,walk,ih]

def zigs : List Nat → Bool → Bool → Bool
  | [],i,j => i==j
  | d::ds,i,j => (d==(if i then 0 else 2)) && zigs ds (!i) j

theorem zigzag (ds : List Nat) (i j : Bool) : walk ds i j=zigs (strip ds) i j := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    unfold strip at *
    rw [List.filter_cons]
    cases i <;> by_cases h : d=1 <;> simp [h,walk,ih,zigs]
    all_goals first | rfl | (split <;> simp_all)

theorem trace_value (ds : List Nat) : trace ds =
    if strip ds=[] then 0
    else if (zigs (strip ds) false false || zigs (strip ds) true true) then 1 else 0 := by
  rw [trace,zigzag,zigzag]
  cases strip ds with
  | nil => rfl
  | cons d t =>
    by_cases u : d=0
    · subst d
      simp [zigs,bit,zero_add]
    simp [zigs,u,bit,add0]

theorem rises_iff (ds : List Nat) : trace ds=1 ↔ strip ds≠[] ∧
    (zigs (strip ds) false false=true ∨ zigs (strip ds) true true=true) := by
  rw [trace_value]
  by_cases v : strip ds=[]
  · simp [v,Ne.symm one_nz]
  cases zigs (strip ds) false false <;> simp [v,Ne.symm one_nz]

def pairs : Nat → List Nat
  | 0 => []
  | n+1 => 2::0::pairs n

theorem pairs_light (k : Nat) : trace (pairs (k+1))=1 := by
  have h (n : Nat) : walk (pairs n) false false=true := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [trace,h];rfl

theorem prepend_one (ds : List Nat) : trace (1::ds)=trace ds := by rfl

end Xinghan.Marked.Wheel
