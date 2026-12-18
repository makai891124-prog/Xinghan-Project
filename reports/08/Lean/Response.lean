import Integer

/-! A rational one-step response is represented by a positive integral multiple B.
    All operations below take place on the lattice itself. -/
open Fourth
namespace Sixth.Response

abbrev Op := AddMonoid.End Site

def tr (B : Op) : ℤ := (B (1,0)).1 + (B (0,1)).2

def det (B : Op) : ℤ :=
  (B (1,0)).1 * (B (0,1)).2 - (B (0,1)).1 * (B (1,0)).2

def center (B : Op) : Op := (2:ℤ) • B - tr B • (1 : Op)

theorem columns (B : Op) (x : Site) :
    B x = x.1 • B (1,0) + x.2 • B (0,1) := by
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  congr 1
  cases x
  simp [Prod.smul_mk]


private theorem op_ext {A B : Op} (h : ∀ x, A x = B x) : A = B := AddMonoidHom.ext h

private theorem op_sub (A B : Op) (x : Site) : (A-B) x = A x - B x := rfl
private theorem op_add (A B : Op) (x : Site) : (A+B) x = A x + B x := rfl
private theorem op_smul (a : ℤ) (B : Op) (x : Site) : (a • B) x = a • B x := rfl
private theorem op_mul (A B : Op) (x : Site) : (A*B) x = A (B x) := rfl

theorem columns_ext {A B : Op} (h : A (1,0) = B (1,0)) (k : A (0,1) = B (0,1)) :
    A = B := by
  apply op_ext
  intro x
  rw [columns A x,columns B x,h,k]

theorem cayley (B : Op) : B^2 = tr B • B - det B • (1 : Op) := by
  apply op_ext
  intro x
  change B (B x) = _
  rw [columns B (B x),columns B x]
  simp only [op_sub, op_smul, AddMonoid.End.one_apply]
  rw [columns B x]
  apply Prod.ext <;> simp [tr,det] <;> ring

theorem tr_center (B : Op) : tr (center B) = 0 := by
  simp only [tr,center,op_sub,op_smul,AddMonoid.End.one_apply]
  simp
  ring

theorem tr_scaled (t : ℤ) (B : Op) : tr (t • B) = t * tr B := by
  simp [tr]
  ring

theorem det_scaled (t : ℤ) (B : Op) : det (t • B) = t^2 * det B := by
  simp [det]
  ring

theorem square_iff (B H : Op) (g : ℤ) (hg : 0 < g) (h : g • H = center B) :
    H^2 = -1 ↔ det (center B) = g^2 := by
  have ht : tr H = 0 := by
    have hz := tr_center B
    rw [← h,tr_scaled] at hz
    exact (mul_eq_zero.mp hz).resolve_left hg.ne'
  rw [cayley H,ht,zero_zsmul,zero_sub,neg_inj,← h,det_scaled]
  constructor
  · intro he
    have hd : det H = 1 := by
      have hf := congrArg (fun F : Op => (F (1,0)).1) he
      change ((det H • (1 : Op)) (1,0)).1 = ((1 : Op) (1,0)).1 at hf
      rw [op_smul] at hf
      simpa using hf
    rw [hd,mul_one]
  · intro he
    have hd : det H = 1 := mul_left_cancel₀ (pow_ne_zero 2 hg.ne') (he.trans (mul_one _).symm)
    rw [hd,one_zsmul]

theorem power_span (B : Op) (n : ℕ) :
    ∃ a b : ℤ, B^n = a • (1 : Op) + b • B := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨-(b*det B),a+b*tr B,?_⟩
    rw [pow_succ,h,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,← sq,cayley]
    apply op_ext
    intro x
    simp only [op_sub,op_add,op_smul,AddMonoid.End.one_apply]
    apply Prod.ext <;> simp <;> ring

theorem center_span (B : Op) (a b : ℤ) :
    center (a • (1 : Op) + b • B) = b • center B := by
  have ht : tr (a • (1 : Op) + b • B) = 2*a + b*tr B := by
    simp only [tr,op_add,op_smul,AddMonoid.End.one_apply]
    simp
    ring
  unfold center
  rw [ht]
  apply op_ext
  intro x
  simp only [op_sub,op_add,op_smul,AddMonoid.End.one_apply]
  apply Prod.ext <;> simp <;> ring

theorem centered_lag (B : Op) (n : ℕ) : ∃ b : ℤ, center (B^n) = b • center B := by
  obtain ⟨a,b,h⟩ := power_span B n
  exact ⟨b,by rw [h,center_span]⟩


def cg (u : Site) : ℤ := ↑(Int.gcd u.1 u.2)

def content (A : Op) : ℤ := ↑(Int.gcd (cg (A (1,0))) (cg (A (0,1))))

theorem content_pos {A : Op} (ha : A ≠ 0) : 0 < content A := by
  unfold content
  apply Int.natCast_pos.mpr
  apply Nat.pos_of_ne_zero
  intro h
  apply ha
  simp [Int.gcd_eq_zero_iff,cg] at h
  exact columns_ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.1 h.2.2)

def divided (g : ℤ) (x : Site) : Site := (x.1 / g, x.2 / g)

def byCols (u v : Site) : Op where
  toFun x := x.1 • u + x.2 • v
  map_zero' := by simp
  map_add' x y := by simp [add_smul]; abel

private theorem byCols_apply (u v : Site) (x : Site) : byCols u v x = x.1 • u + x.2 • v := rfl

def primitive (A : Op) : Op :=
  byCols (divided (content A) (A (1,0))) (divided (content A) (A (0,1)))

private theorem unscale (g : ℤ) (x : Site) (h : g ∣ cg x) : g • divided g x = x := by
  apply Prod.ext
  · simp [divided,Int.mul_ediv_cancel' (h.trans (Int.gcd_dvd_left x.1 x.2))]
  · simp [divided,Int.mul_ediv_cancel' (h.trans (Int.gcd_dvd_right x.1 x.2))]

theorem factor (A : Op) : content A • primitive A = A := by
  apply columns_ext
  · have hh : primitive A (1,0) = divided (content A) (A (1,0)) := by
      rw [primitive,byCols_apply]; simp
    rw [op_smul,hh]
    exact unscale _ _ (Int.gcd_dvd_left _ _)
  · have hh : primitive A (0,1) = divided (content A) (A (0,1)) := by
      rw [primitive,byCols_apply]; simp
    rw [op_smul,hh]
    exact unscale _ _ (Int.gcd_dvd_right _ _)

theorem primitive_iff {B : Op} (h : center B ≠ 0) :
    (primitive (center B))^2 = -1 ↔ det (center B) = (content (center B))^2 :=
  square_iff _ _ _ (content_pos h) (factor _)


theorem content_mul (b : ℤ) (A : Op) :
    content (b • A) = (b.natAbs:ℤ) * content A := by
  have aux (x : Site) : cg (b • x) = (b.natAbs:ℤ) * cg x := by
    simp [cg,Int.gcd_mul_left]
  unfold content
  rw [op_smul,op_smul,aux,aux,Int.gcd_mul_left]
  simp

private theorem op_cancel {A B : Op} {g : ℤ} (hg : g ≠ 0) (hh : g • A = g • B) : A = B := by
  apply op_ext
  intro x
  have he := congrArg (fun F : Op => F x) hh
  change (g • A) x = (g • B) x at he
  rw [op_smul,op_smul] at he
  apply Prod.ext
  · exact mul_left_cancel₀ hg (by simpa using congrArg Prod.fst he)
  · exact mul_left_cancel₀ hg (by simpa using congrArg Prod.snd he)

theorem primitive_pos {A : Op} (ha : A ≠ 0) (b : ℤ) (hb : 0 < b) :
    primitive (b • A) = primitive A := by
  have hc : content (b • A) = b * content A := by
    rw [content_mul, Int.natAbs_of_nonneg hb.le]
  apply op_cancel (show content (b • A) ≠ 0 by rw [hc]; exact mul_ne_zero hb.ne' (content_pos ha).ne')
  rw [factor,hc]
  have hf := factor A
  apply op_ext
  intro x
  rw [op_smul,op_smul,mul_smul]
  have he : (content A • primitive A) x = A x := by rw [hf]
  rw [op_smul] at he
  rw [he]

theorem primitive_neg {A : Op} (ha : A ≠ 0) :
    primitive (-A) = -primitive A := by
  have hc : content (-A) = content A := by
    have h := content_mul (-1) A
    simpa using h
  apply op_cancel (show content (-A) ≠ 0 by rw [hc]; exact (content_pos ha).ne')
  rw [factor,hc]
  apply op_ext
  intro x
  change -A x = (content A • -primitive A) x
  rw [op_smul]
  change -A x = content A • -(primitive A x)
  rw [smul_neg,← op_smul,factor]

theorem lag_trichotomy {B : Op} (h : center B ≠ 0) (n : ℕ) :
    center (B^n) = 0 ∨
    primitive (center (B^n)) = primitive (center B) ∨
    primitive (center (B^n)) = -primitive (center B) := by
  obtain ⟨b,hb⟩ := centered_lag B n
  rw [hb]
  rcases lt_trichotomy b 0 with hneg|hz|hpos
  · right; right
    have hh : b • center B = -((-b) • center B) := by simp
    rw [hh,primitive_neg,primitive_pos h _ (neg_pos.mpr hneg)]
    intro he
    have bad := op_cancel (A := center B) (B := 0) (neg_pos.mpr hneg).ne' (by simpa using he)
    exact h bad
  · left; rw [hz,zero_zsmul]
  · exact Or.inr (Or.inl (primitive_pos h _ hpos))


theorem trace_cycle (A B : Op) : tr (A*B) = tr (B*A) := by
  unfold tr
  rw [op_mul,op_mul,op_mul,op_mul,columns A (B (1,0)),columns A (B (0,1)),
      columns B (A (1,0)),columns B (A (0,1))]
  simp
  ring

theorem center_conj (U V B : Op) (hu : U * V = 1) (hv : V * U = 1) :
    center (U*B*V) = U * center B * V := by
  have ht : tr (U*B*V) = tr B := by
    rw [trace_cycle,← mul_assoc,hv,one_mul]
  unfold center
  rw [ht]
  apply op_ext
  intro x
  have he : U (V x) = x := by rw [← op_mul,hu]; rfl
  simp only [op_mul,op_sub,op_smul,AddMonoid.End.one_apply,map_sub,map_zsmul,he]

private theorem dvd_content (g : ℤ) (A : Op) : g ∣ content (g • A) := by
  rw [content_mul]
  exact dvd_mul_of_dvd_left (by simp) _

private theorem content_right (U V B : Op) : content B ∣ content (U*B*V) := by
  have he : U*B*V = content B • (U * primitive B * V) := by
    apply op_ext
    intro x
    simp only [op_mul,op_smul]
    rw [← map_zsmul,← op_smul,factor]
  rw [he]
  apply dvd_content

theorem content_conj (U V B : Op) (hv : V * U = 1) :
    content (U*B*V) = content B := by
  apply Int.dvd_antisymm (Int.natCast_nonneg _) (Int.natCast_nonneg _) _ (content_right U V B)
  have hd := content_right V U (U*B*V)
  rw [← mul_assoc V (U*B) V,← mul_assoc V U B,hv,one_mul,mul_assoc B V U,hv,mul_one] at hd
  exact hd

theorem primitive_conj (U V B : Op) (hv : V * U = 1) (h : B ≠ 0) :
    primitive (U*B*V) = U * primitive B * V := by
  apply op_cancel (content_pos h).ne'
  rw [← content_conj U V B hv,factor,content_conj U V B hv]
  apply op_ext
  intro x
  simp only [op_mul,op_smul]
  rw [← map_zsmul,← op_smul,factor]

theorem response_conj (U V B : Op) (hu : U * V = 1) (hv : V * U = 1) (h : center B ≠ 0) :
    primitive (center (U*B*V)) = U * primitive (center B) * V := by
  rw [center_conj U V B hu hv,primitive_conj U V _ hv h]


theorem twice_lag (B : Op) (n : ℕ) :
    ∃ a b : ℤ, (2:ℤ) • (B^n) = a • (1 : Op) + b • primitive (center B) := by
  obtain ⟨b,hb⟩ := centered_lag B n
  refine ⟨tr (B^n), b * content (center B),?_⟩
  have hf : (b * content (center B)) • primitive (center B) = b • center B := by
    apply op_ext
    intro x
    rw [op_smul,mul_smul,← op_smul,factor,op_smul]
  rw [hf,← hb]
  unfold center
  abel

theorem response_pos {B : Op} (h : center B ≠ 0) (g : ℤ) (hg : 0 < g) :
    primitive (center (g • B)) = primitive (center B) := by
  have hz := center_span B 0 g
  rw [zero_zsmul,zero_add] at hz
  rw [hz,primitive_pos h g hg]

end Sixth.Response
