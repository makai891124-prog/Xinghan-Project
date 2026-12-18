import LibraryCapacity

/-! Recover the common factor from the sum of the two images. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}


variable {X Y : Op} {S : Set ℕ} {l h n : ℕ}

theorem right_factor (hd : 0 < count D) (le : X.range ≤ D.range) :
    ∃ U : Op, X = D * U := by
  have inj := count_injective hd
  have hn : ∀ x : Site, ∃ y : Site, D y = X x := fun x => le ⟨x,rfl⟩
  choose f hf using hn
  let U : Op :=
    { toFun := f
      map_zero' := inj (by rw [hf,map_zero,map_zero])
      map_add' := fun a b => inj (by rw [hf,map_add,map_add,hf,hf]) }
  exact ⟨U,AddMonoidHom.ext (fun x => (hf x).symm)⟩

theorem cancel_left (hd : 0 < count D) (he : D * A = D * B) : A = B :=
  AddMonoidHom.ext (fun x => count_injective hd (DFunLike.congr_fun he x))

theorem factor_commute (hd : 0 < count D) (e : Commute D X)
    (hx : X = D * A) : Commute D A := by
  apply cancel_left hd
  have he := e.eq
  rw [hx,mul_assoc (D : Op) A D] at he
  exact he

theorem split_factors (hd : 0 < count D) (le : X.range ⊔ Y.range = D.range)
    (hy : 0 < count Y) (hyx : count Y ≤ count X)
    (ex : Commute D X) (ey : Commute D Y) (exy : Commute X Y) :
    ∃ F : Factors X Y, F.d = D := by
  obtain ⟨a,ha⟩ := right_factor hd (le_sup_left.trans_eq le)
  obtain ⟨b,hb⟩ := right_factor hd (le_sup_right.trans_eq le)
  have ea := factor_commute hd ex ha
  have eb := factor_commute hd ey hb
  have eab : Commute a b := by
    have ee := exy.eq
    rw [ha,hb,mul_assoc,mul_assoc D b,← mul_assoc a,← mul_assoc b,
      ea.symm.eq,eb.symm.eq, mul_assoc D a,mul_assoc D b] at ee
    exact cancel_left hd (cancel_left hd ee)
  have hc : Cop a b := by
    apply cop_of_solve
    intro x
    have h : D x ∈ X.range ⊔ Y.range := by rw [le]; exact ⟨x,rfl⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp h
    rw [ha,hb] at he
    refine ⟨u,v,count_injective hd ?_⟩
    rw [map_add]
    exact he
  rw [hb,count_comp] at hy
  rw [ha,hb,count_comp,count_comp] at hyx
  exact ⟨⟨D,a,b,hd,Nat.pos_of_mul_pos_left hy,(Nat.mul_le_mul_left_iff hd).mp hyx,
      ea,eb,eab,hc,ha,hb⟩,rfl⟩

theorem joint_product (F : Factors X Y) (lh : l ≤ h) (hn : h ≤ n) :
    count (Joint F n l h) * count F.d ^ (h-l) = count X ^ h * count Y ^ (n-l) := by
  conv_rhs => lhs; rw [F.plus_eq]
  conv_rhs => rhs; rw [F.minus_eq]
  rw [joint_count,count_comp,count_comp,mul_pow,mul_pow]
  calc
    _ = count F.d ^ (n+(h-l)) * (count F.a ^ h * count F.b ^ (n-l)) := by
      rw [pow_add]; ring
    _ = _ := by rw [show n+(h-l) = h+(n-l) by omega,pow_add]; ring

theorem early_product (F : Factors X Y) (hl : IsLeast S l) (hh : IsGreatest S h)
    (hn : h ≤ n) (K : ℕ) :
    Early X Y n S K ↔ count X ^ h * count Y ^ (n-l) ≤ K * count F.d ^ (h-l) := by
  rw [early_capacity F hl hh hn K,← joint_count,← joint_product F (hh.2 hl.1) hn,
    Nat.mul_le_mul_right_iff (pow_pos F.positive (h-l))]

end Ninth.Library
