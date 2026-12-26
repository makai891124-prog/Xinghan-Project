import TenClock
import TenLocal

/-! 时刻集的模五重心与整数边权。证明不依赖面基点的选取。 -/

namespace Xinghan.Ten

open Classical
open Xinghan.Shadow (Seat)
variable {U V W : Stamp} {j : Time}

open Xinghan.TenLocal (Part center norm weight)
variable {P : Part}

noncomputable def size (U : Stamp) : Int := mass U (fun _ => 1)
noncomputable def height (U : Stamp) : Int := center (size U) (mass U (fun i => i.val))
def Long (U : Stamp) := size U = 2 ∧ ∃ i : Time, U i ∧ U (i+4)
noncomputable def winding (U V : Stamp) := weight (Long U) (Long V) (height V - height U)

theorem add_four (i : Time) : ((i+4).val : Int) = ((i.val : Int)+4)%10 := by
  change (((i.val+4)%10 : Nat) : Int) = _
  omega

theorem shift_four (j : Time) :
    (∃ i : Time, U i ∧ U (i+4)) ↔ ∃ i : Time, U (j+i) ∧ U (j+(i+4)) := by
  constructor
  · rintro ⟨i,h,k⟩
    have eq : j + (i + (10 - j)) = i := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_sub]
      change (j.val+(i.val+(10- j.val+0)%10)%10)%10 = _
      omega
    exact ⟨_,eq.symm ▸ h,by rw [← tick_assoc,eq]; exact k⟩
  · rintro ⟨i,h,k⟩
    exact ⟨_,h,by rwa [tick_assoc]⟩

theorem part_long (valid : P.Valid) (repr : ∀ i : Time, U (j+i) ↔ P.site (i.val : Int))
    (count : size U = P.size) : Long U ↔ P.Long := by
  rw [Long,count,shift_four j]
  unfold TenLocal.Part.Valid at valid
  unfold TenLocal.Part.Long TenLocal.Part.size
  constructor
  · rintro ⟨h,i,a,b⟩
    rw [repr] at a b
    unfold TenLocal.Part.site at a b
    rw [add_four] at b
    split at h <;> split at h <;> omega
  · rintro (⟨a,b,e⟩|⟨a,b,e⟩)
    · have lt : P.lo.toNat < 10 := by omega
      let i : Time := ⟨P.lo.toNat,lt⟩
      refine ⟨by simp [a,b],i,?_⟩
      rw [repr,repr]
      unfold TenLocal.Part.site
      rw [add_four]
      have v : (i.val : Int) = P.lo := by change (P.lo.toNat : Int) = _; omega
      omega
    · have lt : P.mid.toNat < 10 := by omega
      let i : Time := ⟨P.mid.toNat,lt⟩
      refine ⟨by simp [a,b],i,?_⟩
      rw [repr,repr]
      unfold TenLocal.Part.site
      rw [add_four]
      have v : (i.val : Int) = P.mid := by change (P.mid.toNat : Int) = _; omega
      omega

theorem shift_val (i j : Time) : ((j+i).val : Int)%5 = ((j.val : Int)+i.val)%5 := by
  rw [Fin.val_add]
  omega

def coord (n : Int) : Time := ⟨n.toNat % 10,Nat.mod_lt _ (by decide)⟩

theorem coord_eq {n : Int} (lo : 0 ≤ n) (hi : n < 10) : ((coord n).val : Int) = n := by
  change ((n.toNat % 10 : Nat) : Int) = n
  omega

theorem site_coord (h : P.Valid) (i : Time) :
    P.site (i.val : Int) ↔ i = coord P.mid ∨
      (P.lo ≠ -1 ∧ i = coord P.lo) ∨ (P.hi ≠ -1 ∧ i = coord P.hi) := by
  unfold TenLocal.Part.Valid at h
  have m := coord_eq (n := P.mid) (by omega) (by omega)
  have l : P.lo ≠ -1 → ((coord P.lo).val : Int) = P.lo :=
    fun _ => coord_eq (by omega) (by omega)
  have r : P.hi ≠ -1 → ((coord P.hi).val : Int) = P.hi :=
    fun _ => coord_eq (by omega) (by omega)
  unfold TenLocal.Part.site
  by_cases a : P.lo = -1 <;> by_cases b : P.hi = -1 <;> simp only [Fin.ext_iff] <;> omega

theorem part_mass (h : P.Valid) (repr : ∀ i : Time, U (j+i) ↔ P.site (i.val : Int))
    (f : Time → Int) :
    mass U f = f (j + coord P.mid) + (if P.lo = -1 then 0 else f (j + coord P.lo)) +
      (if P.hi = -1 then 0 else f (j + coord P.hi)) := by
  rw [mass_rotate f j]
  have eq (i : Time) := (repr i).trans (site_coord h i)
  unfold TenLocal.Part.Valid at h
  have m := coord_eq (n := P.mid) (by omega) (by omega)
  have l : P.lo ≠ -1 → ((coord P.lo).val : Int) = P.lo :=
    fun _ => coord_eq (by omega) (by omega)
  have r : P.hi ≠ -1 → ((coord P.hi).val : Int) = P.hi :=
    fun _ => coord_eq (by omega) (by omega)
  by_cases a : P.lo = -1 <;> by_cases b : P.hi = -1 <;> simp [a,b] at eq ⊢
  · exact mass_at _ eq
  · refine mass_two _ ?_ eq; intro z; rw [z] at m; omega
  · refine mass_two _ ?_ eq; intro z; rw [z] at m; omega
  · rw [Int.add_assoc]
    refine mass_three _ ?_ ?_ ?_ eq
    · intro z; rw [z] at m; omega
    · intro z; rw [z] at m; omega
    · intro z; rw [z] at l; omega


theorem part_size (h : P.Valid) (repr : ∀ i : Time, U (j+i) ↔ P.site (i.val : Int)) :
    size U = P.size := by
  rw [size,part_mass h repr]
  rfl

theorem part_height (h : P.Valid) (repr : ∀ i : Time, U (j+i) ↔ P.site (i.val : Int)) :
    height U % 5 = (j.val + P.a) % 5 := by
  rw [height,part_size h repr,part_mass h repr]
  have m := shift_val (coord P.mid) j
  have l := shift_val (coord P.lo) j
  have r := shift_val (coord P.hi) j
  unfold TenLocal.Part.Valid at h
  rw [coord_eq (n := P.mid) (by omega) (by omega)] at m
  have hl : P.lo ≠ -1 → ((coord P.lo).val : Int) = P.lo :=
    fun _ => coord_eq (by omega) (by omega)
  have hr : P.hi ≠ -1 → ((coord P.hi).val : Int) = P.hi :=
    fun _ => coord_eq (by omega) (by omega)
  unfold TenLocal.Part.a center TenLocal.Part.size TenLocal.Part.sum norm
  by_cases a : P.lo = -1 <;> by_cases b : P.hi = -1 <;>
    simp [a,b] at hl hr ⊢ <;> omega

theorem triad_height (tri : ∀ i : Time, U (j+i) ↔ i = 7 ∨ i = 0 ∨ i = 3) :
    ¬ Long U ∧ height U % 5 = (j.val : Int) % 5 := by
  have eq (f : Time → Int) : mass U f = f (j+7) + (f (j+0) + f (j+3)) := by
    rw [mass_rotate f j]
    exact mass_three _ (by decide) (by decide) (by decide) tri
  have sz : size U = 3 := by rw [size,eq]; rfl
  refine ⟨fun h => (by have := h.1; omega),?_⟩
  rw [height,sz,eq]
  have a := shift_val 7 j
  have b := shift_val 0 j
  have c := shift_val 3 j
  simp [center,norm] at a b c ⊢
  omega

theorem winding_reverse (U V : Stamp) : winding U V = -winding V U := by
  unfold winding
  rw [show height V - height U = -(height U - height V) by omega,TenLocal.weight_neg]

theorem weight_mod {d e : Int} (p q : Prop) (eq : d % 5 = e % 5) :
    weight p q d = weight p q e := by
  have same : norm d = norm e := by unfold norm; omega
  unfold weight
  rw [same]

theorem edge_from_triad (tri : ∀ i : Time, U (j+i) ↔ i = 7 ∨ i = 0 ∨ i = 3)
    (h : P.Valid) (repr : ∀ i : Time, V (j+i) ↔ P.site (i.val : Int)) : winding U V = P.a := by
  obtain ⟨short,ht⟩ := triad_height tri
  have p := part_height h repr
  have val : norm (height V - height U) = P.a := by
    have r := P.range
    unfold norm; omega
  simp [winding,weight,short,val]



theorem diameter_point {i k : Time} (sep : (k.val : Int) = (i.val : Int) + 5)
    (eq : ∀ a, U a ↔ a = i ∨ a = k) :
    ¬ Long U ∧ height U = norm i.val := by
  have ne : i ≠ k := by intro e; rw [e] at sep; omega
  have sz : size U = 2 := by rw [size,mass_two _ ne eq]; rfl
  constructor
  · rintro ⟨_,a,h,b⟩
    have w := add_four a
    rcases (eq a).mp h with e|e <;> rcases (eq (a+4)).mp b with f|f <;>
      rw [f,e] at w <;> omega
  · rw [height,sz,mass_two _ ne eq]
    simp [center,norm]; omega

def basePoint : Seat → Int
  | .p => 2
  | .q => 4
  | .r => 1
  | .s => 3
  | .t => 0

theorem rim_height (seat : Seat) : ¬ Long (outer seat) ∧ height (outer seat) = norm (basePoint seat) := by
  cases seat
  · exact diameter_point (i := 2) (k := 7) rfl (fun _ => Iff.rfl)
  · exact diameter_point (i := 4) (k := 9) rfl (fun _ => Iff.rfl)
  · exact diameter_point (i := 1) (k := 6) rfl (fun _ => Iff.rfl)
  · exact diameter_point (i := 3) (k := 8) rfl (fun _ => Iff.rfl)
  · exact diameter_point (i := 0) (k := 5) rfl (fun _ => Iff.rfl)

theorem rim_winding (seat : Seat) : winding (outer seat) (outer (Shadow.next seat)) = 2 := by
  simp only [winding,(rim_height seat).2,(rim_height (Shadow.next seat)).2,weight,
    (rim_height seat).1,false_and,↓reduceIte]
  cases seat <;> rfl


end Xinghan.Ten
