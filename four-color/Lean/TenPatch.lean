import TenLocal

/-!
# 相邻时刻集的整数提升

只在相位差超过 2 时才需修正。先证差超过 2 迫使一左一右的两个长对，
再由三时刻覆盖证明任意两个长对都具有这样的相位差。
-/

namespace Xinghan.TenLocal

variable {U V : Part}

theorem Part.site_bounds (h : U.Valid) {j : Int} (m : U.site j) : 1 ≤ j ∧ j ≤ 9 := by
  unfold Part.site at m
  unfold Part.Valid at h
  omega

theorem Cover.rev (h : Cover U V) (hu : U.Valid) (hv : V.Valid) : Cover U.rev V.rev := by
  intro i hi hi'
  obtain ⟨j,jl,jh,t⟩ := h ((18-i)%10) (by omega) (by omega)
  let k := i + ((18-i)%10 + 2 - j)
  have nz : 1 ≤ j%10 := t.elim (fun m => (Part.site_bounds hu m).1)
    (fun m => (Part.site_bounds hv m).1)
  have eq : 10 - k%10 = j%10 := by unfold k; omega
  refine ⟨k,by unfold k; omega,by unfold k; omega,?_⟩
  rw [Part.rev_site hu,Part.rev_site hv,eq]
  exact t

/-- 三点集的首尾间距至少为三，模五中心为 -2 时只能保留 1 与 5。
    两点集由二点之和模五余 1 得到同样的结论。 -/
theorem minus_two (hu : U.Valid) (neg : U.a = -2) : U.lo = 1 ∧ U.mid = 5 := by
  unfold Part.Valid at hu
  by_cases l : U.lo = -1 <;> by_cases r : U.hi = -1 <;>
    simp [Part.a,Part.size,Part.sum,center,norm,l,r] at neg <;> omega

theorem plus_two (hu : U.Valid) (pos : U.a = 2) : U.hi = 9 ∧ U.mid = 5 := by
  have h := minus_two hu.rev (by rw [Part.rev_a hu,pos])
  simp only [Part.rev,revPt] at h
  split at h <;> omega

theorem no_four (hu : U.Valid) (hv : V.Valid) (dis : Apart U V)
    (neg : U.a = -2) (pos : V.a = 2) : False := by
  exact dis 5 (.inl (minus_two hu neg).2.symm) (.inl (plus_two hv pos).2.symm)

/-- 对端中心为 +1 时，它不能占用 1 或 5。若它只是单点 6，
    则时刻 2、3、4 均未被覆盖。因此它必含 4 和 8。 -/
theorem right_pair (hu : U.Valid) (hv : V.Valid) (dis : Apart U V) (cover : Cover U V)
    (neg : U.a = -2) (one : V.a = 1) :
    V.lo = -1 ∧ V.mid = 4 ∧ V.hi = 8 := by
  obtain ⟨ul,um⟩ := minus_two hu neg
  have off1 := dis 1 (.inr (.inl ⟨by omega,ul.symm⟩))
  have off5 := dis 5 (.inl um.symm)
  obtain ⟨j,lo,hi,hit⟩ := cover 2 (by decide) (by decide)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hit
  have vl : V.lo ≠ 1 := fun h => off1 (.inr (.inl ⟨by omega,h.symm⟩))
  have vm : V.mid ≠ 5 := fun h => off5 (.inl h.symm)
  have miss : ¬ U.site j := by
    unfold Part.Valid at hu
    unfold Part.site
    omega
  have use := hit.resolve_left miss
  clear hit hu off1 off5 miss neg
  have vc : V.lo = 2 ∨ V.mid = 4 := by
    unfold Part.Valid at hv
    unfold Part.site at use
    omega
  clear use lo hi
  unfold Part.Valid at hv
  by_cases l : V.lo = -1 <;> by_cases r : V.hi = -1 <;>
    simp [Part.a,Part.size,Part.sum,center,norm,l,r] at one <;> omega

theorem wide_positive (hu : U.Valid) (hv : V.Valid) (dis : Apart U V) (cover : Cover U V)
    (neg : U.a = -2) (pos : 1 ≤ V.a) :
    U.Long ∧ V.Long ∧ V.a - U.a = 3 := by
  have one : V.a = 1 := by
    have h := V.range
    have notTwo : V.a ≠ 2 := no_four hu hv dis neg
    omega
  obtain ⟨vl,vm,vh⟩ := right_pair hu hv dis cover neg one
  obtain ⟨ul,um⟩ := minus_two hu neg
  have off8 : ¬ U.site 8 := dis.reverse 8 (.inr (.inr ⟨by omega,vh.symm⟩))
  unfold Part.site at off8
  unfold Part.Valid at hu
  exact ⟨.inl ⟨by omega,by omega,by omega⟩,.inr ⟨vl,by omega,by omega⟩,by omega⟩

theorem wide (hu : U.Valid) (hv : V.Valid) (dis : Apart U V) (cover : Cover U V)
    (large : 3 ≤ V.a - U.a) : U.Long ∧ V.Long ∧ V.a - U.a = 3 := by
  have a := U.range
  have b := V.range
  by_cases neg : U.a = -2
  · exact wide_positive hu hv dis cover neg (by omega)
  have r := wide_positive hv.rev hu.rev (dis.reverse.rev hv hu) (cover.reverse.rev hv hu)
    (by rw [Part.rev_a hv]; omega) (by rw [Part.rev_a hu]; omega)
  rw [Part.rev_long hv,Part.rev_long hu,Part.rev_a hu,Part.rev_a hv] at r
  exact ⟨r.2.1,r.1,by omega⟩

def Left (U : Part) := U.lo ≠ -1 ∧ U.hi = -1 ∧ U.mid = U.lo + 4
def Right (U : Part) := U.lo = -1 ∧ U.hi ≠ -1 ∧ U.hi = U.mid + 4

theorem left_bound (ul : Left U) {i : Int} (h : U.site i) :
    i = U.lo ∨ i = U.lo + 4 := by
  unfold Left at ul
  unfold Part.site at h
  omega

theorem right_bound (vr : Right V) {i : Int} (h : V.site i) :
    i = V.hi ∨ i = V.hi - 4 := by
  unfold Right at vr
  unfold Part.site at h
  omega

theorem left_range (hu : U.Valid) (ul : Left U) : 1 ≤ U.lo ∧ U.lo ≤ 2 := by
  unfold Part.Valid at hu
  unfold Left at ul
  omega

theorem right_range (hv : V.Valid) (vr : Right V) : 8 ≤ V.hi ∧ V.hi ≤ 9 := by
  unfold Part.Valid at hv
  unfold Right at vr
  omega

theorem no_lefts (hu : U.Valid) (hv : V.Valid) (cover : Cover U V)
    (ul : Left U) (vl : Left V) : False := by
  obtain ⟨i,lo,hi,t⟩ := cover 7 (by decide) (by decide)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at t
  have a := left_range hu ul
  have b := left_range hv vl
  rcases t with h|h
  · have := left_bound ul h
    omega
  · have := left_bound vl h
    omega

theorem no_rights (hu : U.Valid) (hv : V.Valid) (cover : Cover U V)
    (ur : Right U) (vr : Right V) : False := by
  obtain ⟨i,lo,hi,t⟩ := cover 1 (by decide) (by decide)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at t
  have a := right_range hu ur
  have b := right_range hv vr
  rcases t with h|h
  · have := right_bound ur h
    omega
  · have := right_bound vr h
    omega

/-- 左右两长对的外侧点恰好相距七。内外两个间隔分别提供一个不等式。 -/
theorem seven (hu : U.Valid) (hv : V.Valid) (cover : Cover U V)
    (ul : Left U) (vr : Right V) : V.hi - U.lo = 7 := by
  have a := left_range hu ul
  have b := right_range hv vr
  have lb : 7 ≤ V.hi - U.lo := by
    obtain ⟨j,lo,hi,t⟩ := cover 9 (by decide) (by decide)
    rcases t with h|h
    · have := left_bound ul h
      omega
    · have := right_bound vr h
      omega
  have ub : V.hi - U.lo ≤ 7 := by
    obtain ⟨j,lo,hi,t⟩ := cover 2 (by decide) (by decide)
    rcases t with h|h
    · have := left_bound ul h
      omega
    · have := right_bound vr h
      omega
  omega

theorem left_right (hu : U.Valid) (hv : V.Valid) (cover : Cover U V)
    (ul : Left U) (vr : Right V) : V.a - U.a = 3 ∨ V.a - U.a = -3 := by
  have a := left_range hu ul
  have b := right_range hv vr
  have diff := seven hu hv cover ul vr
  obtain ⟨l,r,m⟩ := ul
  obtain ⟨l',r',m'⟩ := vr
  simp [Part.a,Part.size,Part.sum,center,norm,l,r,l',r']
  have ends : U.lo = 1 ∨ U.lo = 2 := by omega
  rcases ends with ulo|ulo
  · have h1 : U.mid = 5 := by omega
    have h2 : V.mid = 4 := by omega
    have h3 : V.hi = 8 := by omega
    rw [ulo,h1,h2,h3]
    decide
  · have h1 : U.mid = 6 := by omega
    have h2 : V.mid = 5 := by omega
    have h3 : V.hi = 9 := by omega
    rw [ulo,h1,h2,h3]
    decide

theorem longs (hu : U.Valid) (hv : V.Valid) (cover : Cover U V)
    (ul : U.Long) (vl : V.Long) : V.a - U.a = 3 ∨ V.a - U.a = -3 := by
  rcases ul with u|u <;> rcases vl with v|v
  · exact (no_lefts hu hv cover u v).elim
  · exact left_right hu hv cover u v
  · have := left_right hv hu cover.reverse v u
    omega
  · exact (no_rights hu hv cover u v).elim

theorem exact_weight {L R : Prop} {d : Int}
    (h : L ∧ R ↔ d = 3 ∨ d = -3) (bounds : -3 ≤ d ∧ d ≤ 3) : weight L R d = d := by
  by_cases wide : L ∧ R
  · obtain ⟨l,r⟩ := wide
    rcases h.mp ⟨l,r⟩ with rfl|rfl <;> simp [weight,l,r,norm]
  · have small : -2 ≤ d ∧ d ≤ 2 := by
      have no := mt h.mpr wide
      omega
    have neg : ¬ (L ∧ R ∧ norm d = 2) := fun k => wide ⟨k.1,k.2.1⟩
    have pos : ¬ (L ∧ R ∧ norm d = -2) := fun k => wide ⟨k.1,k.2.1⟩
    rw [weight,ite_eq_right neg,ite_eq_right pos,norm_small small.1 small.2]

theorem local_lift (hu : U.Valid) (hv : V.Valid) (dis : Apart U V) (cover : Cover U V) :
    weight U.Long V.Long (V.a - U.a) = V.a - U.a := by
  apply exact_weight
  · refine ⟨fun h => longs hu hv cover h.1 h.2,?_⟩
    rintro (h|h)
    · exact (wide hu hv dis cover (by omega)).imp_right And.left
    · have r := wide hv hu dis.reverse cover.reverse (by omega)
      exact ⟨r.2.1,r.1⟩
  · by_cases h : 3 ≤ V.a - U.a
    · have k := (wide hu hv dis cover h).2.2
      omega
    by_cases h' : 3 ≤ U.a - V.a
    · have k := (wide hv hu dis.reverse cover.reverse h').2.2
      omega
    omega

end Xinghan.TenLocal
