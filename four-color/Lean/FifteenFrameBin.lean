import FifteenFrameWitness

/-!
每个位置有三种单独改变的必要开支，每问至多覆盖两种。两张镜面对全体此类提问可保持相同，仍须另问。第三部分由一个独立的比较任务给出。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

def bin (k : Nat) : List (Shadow n) → List Mask
  | [] => []
  | .point i m::s => if k=i.val then m::bin k s else bin k s
  | _::s => bin k s

def constants : List (Shadow n) → List (Quiet → Bool)
  | [] => []
  | .constant g::s => g::constants s
  | _::s => constants s

def tallyAt (a : Quiet) : List Mask → Nat
  | [] => 0
  | m::r => (m.test a).toNat + tallyAt a r

def charge (s : List (Shadow n)) := subtotal (fun i => (bin i s).length) n

theorem charge_point (s : List (Shadow n)) (i : Fin n) (m : Mask) :
    charge (.point i m::s)=1+charge s := by
  have a : (fun k => (bin k (.point i m::s)).length) =
      (fun k => (if k=i.val then 1 else 0)+(bin k s).length) := by
    funext k
    by_cases h : k=i.val <;> simp [bin,h,Nat.add_comm]
  rw [charge,a,plus,single,ite_eq_left i.isLt];rfl

theorem invoice (s : List (Shadow n)) :
    s.length=charge s+(links s).length+(constants s).length := by
  induction s with
  | nil => simp [charge,bin,flat_charge,links,constants]
  | cons p s ih =>
    cases p with
    | point i m => simp only [List.length_cons,charge_point,links,constants];omega
    | bridge l =>
      have eq : charge (.bridge l::s)=charge s := rfl
      simp only [List.length_cons,eq,links,constants];omega
    | constant g =>
      have eq : charge (.constant g::s)=charge s := rfl
      simp only [List.length_cons,eq,links,constants];omega

theorem primaries (a : Quiet) (i : Fin n) (w : Word n) (s : List (Shadow n)) :
    difference a w a (flip w i) s=tallyAt a (bin i.val s) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [difference,ih]
    cases p with
    | point j m =>
      by_cases h : i=j
      · subst j
        simp only [bin,↓reduceIte,tallyAt,calm,flip,Mask.value]
        congr 1
        cases m.base <;> cases m.test a <;> cases w i <;> cases m.rev <;> rfl
      have ne : i.val≠j.val := fun e => h (Fin.ext e)
      simp [bin,calm,flip,ne,Ne.symm h,cost]
    | bridge q => simp [calm,cost,bin]
    | constant f => simp [calm,cost,bin]

theorem cover {d} {s : List (Shadow n)} (h : Paid d s) (a : Quiet) (i : Fin n) :
    d≤tallyAt a (bin i.val s) := by
  rw [←primaries a i (zero n)]
  exact h.known _ _ _ _ (.inr (neighboring _ _))

theorem double_bound (l : List Mask) :
    tallyAt 0 l+tallyAt 1 l+tallyAt 2 l ≤ 2*l.length := by
  induction l with
  | nil => decide
  | cons m s ih =>
    have q := m.size
    simp only [tallyAt,List.length_cons];omega

theorem two_directions {e} {s : List (Shadow n)} (h : Paid (2*e+1) s)
    (k : Nat) (u : k<n) : 3*e+2≤(bin k s).length := by
  have f (a : Quiet) : 2*e+1 ≤ tallyAt a (bin k s) := cover h a ⟨k,u⟩
  have t := double_bound (bin k s)
  have i := f 0
  have j := f 1
  have l := f 2
  omega

theorem point_need {e} {s : List (Shadow n)} (h : Paid (2*e+1) s) :
    n*(3*e+2)≤charge s := by
  rw [←flat_charge]
  exact mean (two_directions h)

theorem twin (s : List (Shadow n)) (w : Word n) :
    difference 1 w 3 w s ≤ (constants s).length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons p s ih =>
    rw [difference]
    cases p with
    | point i m => simpa [calm,Mask.value,m.same,constants,cost] using ih
    | bridge q => simpa [calm,constants,cost] using ih
    | constant g =>
      have h := cost_le (g 1) (g 3)
      simp only [calm,constants,List.length_cons];omega

theorem mirror_need {d} {s : List (Shadow n)} (h : Paid d s) :
    d≤(constants s).length :=
  Nat.le_trans (h.known 1 3 (zero n) (zero n) (.inl (by decide))) (twin _ _)

theorem fixed_need {e} {s : List (Query n)} (k : 0<n) (h : Narrow (2*e+1) s) :
    n*(3*e+2)+(2*e+1)+((n+1)*e+(n+2)/2) ≤ s.length := by
  obtain ⟨r,l⟩ := shadows s
  have g := pays h l
  have a := point_need g
  have b := mirror_need g
  have c := fixed_lower k ((distance_iff e (links r)).mpr g.probe)
  rw [l.1,invoice r]
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at c
  omega

end Xinghan.Marked.Contact.Span.Echo.Compass
