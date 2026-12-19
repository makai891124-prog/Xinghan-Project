import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz79sBudget : (by
  classical
  exact
    ∀ (U : Finset ℕ) (m t d : ℕ), d < m → m + t ≤ U.card →
      let L := U.powersetCard m
      let R := U.powersetCard t
      let err := fun (X : Finset ℕ) (b : Finset ℕ → Prop) =>
        (R.filter fun Y => ¬ (b Y ↔ Disjoint X Y)).card
      let h := Nat.choose (U.card - m) t - Nat.choose (U.card - m - (d+1)) t
      2*d ≤ U.card → ∀ (P : Finset ℕ) (q : ℕ)
        (enc : ℕ → Finset ℕ → Fin q) (dec : ℕ → Fin q → Finset ℕ → Prop),
        P.card * h * (L.card - q * Nat.choose U.card d) ≤
          ∑ p ∈ P, ∑ X ∈ L, err X (dec p (enc p X))) := by
  classical
  have radius :
    ∀ (U : Finset ℕ) (m t d : ℕ), d < m → m + t ≤ U.card →
      let L := U.powersetCard m
      let R := U.powersetCard t
      let err := fun (X : Finset ℕ) (b : Finset ℕ → Prop) =>
        (R.filter fun Y => ¬ (b Y ↔ Disjoint X Y)).card
      let h := Nat.choose (U.card - m) t - Nat.choose (U.card - m - (d+1)) t
      (∀ (F : Finset (Finset ℕ)) (b : Finset ℕ → Prop), F ⊆ L →
        (∀ X ∈ F, err X b < h) → ∀ X ∈ F, ∀ Z ∈ F, (X \ Z).card ≤ d) ∧
      (m + d + 1 ≤ U.card → ∃ X ∈ L, ∃ Z ∈ L, ∃ b : Finset ℕ → Prop,
        (X \ Z).card = d+1 ∧ err X b = h ∧ err Z b = h) := by
    intro U m t d hd hm L R err h
    let D := fun X : Finset ℕ => R.filter fun Y => Disjoint X Y
    have cnt (X : Finset ℕ) (hx : X ⊆ U) :
        (D X).card = Nat.choose (U.card-X.card) t := by
      have e : D X = (U \ X).powersetCard t := by
        ext Y
        simp only [D,R,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_sdiff]
        rw [disjoint_comm (a := Y)]
        tauto
      rw [e,Finset.card_powersetCard,Finset.card_sdiff_of_subset hx]
    have diff (X Z) (hx : X ∈ L) (hz : Z ∈ L) :
        (D X \ D Z).card = Nat.choose (U.card-m) t -
          Nat.choose (U.card-m-(X \ Z).card) t := by
      obtain ⟨xs,xc⟩ := Finset.mem_powersetCard.mp hx
      obtain ⟨zs,zc⟩ := Finset.mem_powersetCard.mp hz
      have e : D X ∩ D Z = D (X ∪ Z) := by
        ext Y
        simp [D,and_assoc]
        tauto
      have r := Finset.card_sdiff_add_card (D X) (D Z)
      have u := Finset.card_union_add_card_inter (D X) (D Z)
      have size := Finset.card_sdiff_add_card X Z
      have q : U.card - (X ∪ Z).card = U.card-m-(X \ Z).card := by omega
      rw [e,cnt _ (Finset.union_subset xs zs),q,cnt X xs,xc] at u
      omega
    have sym (X Z) (hx : X ∈ L) (hz : Z ∈ L) : (X \ Z).card = (Z \ X).card := by
      have a := (Finset.mem_powersetCard.mp hx).2
      have b := (Finset.mem_powersetCard.mp hz).2
      have c := Finset.card_sdiff_add_card X Z
      have e := Finset.card_sdiff_add_card Z X
      rw [Finset.union_comm] at e
      omega
    constructor
    · intro F b sub hb X x Z z
      by_contra! big
      let E := fun A => R.filter fun Y => ¬ (b Y ↔ Disjoint A Y)
      have incl : (D X \ D Z) ∪ (D Z \ D X) ⊆ E X ∪ E Z := by
        intro Y hy
        simp only [D,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter] at hy
        simp only [E,Finset.mem_union,Finset.mem_filter]
        tauto
      have dis : Disjoint (D X \ D Z) (D Z \ D X) :=
        Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1
      have q := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint dis,diff X Z (sub x) (sub z),diff Z X (sub z) (sub x),
        sym Z X (sub z) (sub x)] at q
      have l := Nat.choose_le_choose t (show U.card-m-(X \ Z).card ≤ U.card-m-(d+1) by omega)
      have a : (E X).card < h := hb X x
      have c : (E Z).card < h := hb Z z
      unfold h at a c
      omega
    · intro n
      obtain ⟨X,xs,xc⟩ := Finset.exists_subset_card_eq (show m ≤ U.card by omega)
      obtain ⟨A,asub,ac⟩ := Finset.exists_subset_card_eq (show d+1 ≤ X.card by omega)
      obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq (show d+1 ≤ (U \ X).card by
        rw [Finset.card_sdiff_of_subset xs];omega)
      obtain ⟨bu,bx⟩ := Finset.subset_sdiff.mp bs
      let Z := (X \ A) ∪ B
      have x : X ∈ L := Finset.mem_powersetCard.mpr ⟨xs,xc⟩
      have z : Z ∈ L := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset
          (Finset.sdiff_subset.trans xs) bu,?_⟩
        unfold Z
        rw [Finset.card_union_of_disjoint (bx.symm.mono_left Finset.sdiff_subset),
          Finset.card_sdiff_of_subset asub]
        omega
      have e : X \ Z = A := by
        ext i
        have a : i ∈ A → i ∈ X := fun r => asub r
        have b : i ∈ B → i ∉ X := fun r => Finset.disjoint_left.mp bx r
        simp only [Z,Finset.mem_sdiff,Finset.mem_union]
        tauto
      refine ⟨X,x,Z,z,fun Y => Disjoint X Y ∧ Disjoint Z Y,by rw [e,ac],?_,?_⟩
      · have r : R.filter (fun Y => ¬ ((Disjoint X Y ∧ Disjoint Z Y) ↔ Disjoint X Y)) = D X \ D Z := by
          ext Y
          simp only [D,Finset.mem_sdiff,Finset.mem_filter]
          tauto
        refine Eq.trans ?_ ((congrArg Finset.card r).trans ?_)
        · unfold err; congr 2
        rw [diff X Z x z,e,ac]
      · have r : R.filter (fun Y => ¬ ((Disjoint X Y ∧ Disjoint Z Y) ↔ Disjoint Z Y)) = D Z \ D X := by
          ext Y
          simp only [D,Finset.mem_sdiff,Finset.mem_filter]
          tauto
        refine Eq.trans ?_ ((congrArg Finset.card r).trans ?_)
        · unfold err; congr 2
        rw [diff Z X z x,sym Z X z x,e,ac]
  have occupancy :
    ∀ (U : Finset ℕ) (m : ℕ) (F : Finset (Finset ℕ)), F ⊆ U.powersetCard m →
      let S := ((F ×ˢ F).image fun p => (p.1 \ p.2).card).erase 0
      F.card ≤ Nat.choose U.card S.card := by
    intro U m F h S
    have sub (X : ↥F) : X.val ⊆ U := (Finset.mem_powersetCard.mp (h X.property)).1
    have size (X : ↥F) : X.val.card = m := (Finset.mem_powersetCard.mp (h X.property)).2
    have sm : S.card ≤ m := by
      have r : S ⊆ Finset.range (m+1) \ {0} := by
        intro i hi
        obtain ⟨n,a⟩ := Finset.mem_erase.mp hi
        obtain ⟨⟨X,Y⟩,p,rfl⟩ := Finset.mem_image.mp a
        have b := size ⟨X,(Finset.mem_product.mp p).1⟩
        have c : (X \ Y).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
        change X.card = m at b
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),by simpa using n⟩
      refine (Finset.card_le_card r).trans ?_
      rw [Finset.card_sdiff_of_subset (by simp),Finset.card_range,Finset.card_singleton]
      omega
    let T := U.powersetCard S.card
    let v := fun (Y : ↥F) (A : ↥T) => if A.val ⊆ Y.val then (1:ℚ) else 0
    have li : LinearIndependent ℚ v := by
      apply Fintype.linearIndependent_iff.mpr
      intro g hg X
      let M := fun (w : ↥F → ℚ) (A : Finset ℕ) => ∑ Y, if A ⊆ Y.val then w Y else 0
      have down (k) (hk : k ≤ S.card) (A : Finset ℕ) (a : A ⊆ U) (b : A.card = k) : M g A = 0 := by
        induction hk using Nat.decreasingInduction generalizing A with
        | self =>
          have e := congrFun hg (⟨A,Finset.mem_powersetCard.mpr ⟨a,b⟩⟩ : ↥T)
          simpa [M,Finset.sum_apply,v] using e
        | of_succ k hk ih =>
          have e : (↑(m-k:ℕ):ℚ)*M g A = ∑ i ∈ U \ A, M g (insert i A) := by
            unfold M
            rw [Finset.sum_comm (s := U \ A),Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro Y _
            by_cases q : A ⊆ Y.val
            · have u : (U \ A).filter (fun i => i ∈ Y.val) = Y.val \ A := by
                ext i
                have z : i ∈ Y.val → i ∈ U := fun l => sub Y l
                simp only [Finset.mem_filter,Finset.mem_sdiff]
                tauto
              simp only [Finset.insert_subset_iff,q,and_true,ite_true,← Finset.sum_filter,u,
                Finset.sum_const,Finset.card_sdiff_of_subset q,size,b,nsmul_eq_mul]
            simp [Finset.insert_subset_iff,q]
          have z : ∀ i ∈ U \ A, M g (insert i A) = 0 := by
            intro i hi
            obtain ⟨l,r⟩ := Finset.mem_sdiff.mp hi
            exact ih _ (Finset.insert_subset l a) (by rw [Finset.card_insert_of_notMem r,b])
          rw [Finset.sum_eq_zero z] at e
          exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (show m-k ≠ 0 by omega))
      let d := fun Y : ↥F => (X.val \ Y.val).card
      have iter (B : Finset ℕ) (w : ↥F → ℚ)
          (r : ∀ A : Finset ℕ, A ⊆ U → A.card ≤ B.card → M w A = 0) :
          (∑ Y, w Y * ∏ i ∈ B, ((i:ℚ) - d Y)) = 0 := by
        induction B using Finset.induction_on generalizing w with
        | empty => simpa [M] using r ∅ (Finset.empty_subset _) le_rfl
        | @insert i B hi ih =>
          rw [Finset.card_insert_of_notMem hi] at r
          let u := fun Y => w Y*((i:ℚ)-d Y)
          have l (A : Finset ℕ) (a : A ⊆ U) (b : A.card ≤ B.card) : M u A = 0 := by
            have e : M u A = ((i:ℚ)-m)*M w A + ∑ j ∈ X.val, M w (insert j A) := by
              unfold M
              rw [Finset.sum_comm (s := X.val),Finset.mul_sum,← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro Y _
              by_cases q : A ⊆ Y.val
              · have h : X.val.filter (fun j => j ∈ Y.val) = X.val ∩ Y.val := by ext;simp
                have c : d Y + (X.val ∩ Y.val).card = m := by
                  unfold d
                  have e := Finset.card_sdiff_add_card X.val Y.val
                  have z := Finset.card_union_add_card_inter X.val Y.val
                  rw [← size X]
                  omega
                have f : (d Y : ℚ) + (↑(X.val ∩ Y.val).card:ℚ) = m := by exact_mod_cast c
                simp only [u,Finset.insert_subset_iff,q,and_true,ite_true,← Finset.sum_filter,h,
                  Finset.sum_const,nsmul_eq_mul]
                linarith only [congrArg (fun x : ℚ => w Y*x) f]
              simp [Finset.insert_subset_iff,q]
            rw [e,r A a (by omega),mul_zero,zero_add]
            apply Finset.sum_eq_zero
            intro j hj
            exact r _ (Finset.insert_subset (sub X hj) a) ((Finset.card_insert_le _ _).trans (by omega))
          simpa only [u,Finset.prod_insert hi,mul_assoc] using ih u l
      have e := iter S g fun A a b => down _ b A a rfl
      rw [Finset.sum_eq_single X] at e
      · refine (mul_eq_zero.mp e).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
        intro i hi
        have q := (Finset.mem_erase.mp hi).1
        simpa [d] using q
      · intro Y _ ne
        have p : d Y ≠ 0 := by
          intro e
          have s : X.val ⊆ Y.val := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp e)
          exact ne (Subtype.ext (Finset.eq_of_subset_of_card_le s (by rw [size,size])).symm)
        have m : d Y ∈ S := Finset.mem_erase.mpr ⟨p,Finset.mem_image.mpr
          ⟨(X.val,Y.val),Finset.mem_product.mpr ⟨X.property,Y.property⟩,rfl⟩⟩
        rw [Finset.prod_eq_zero m (sub_self _),mul_zero]
      · simp
    simpa [Module.finrank_pi,T,Finset.card_powersetCard] using li.fintype_card_le_finrank
  intro U m t d hd hm L R err h half P q enc dec
  have bound (p) : h * (L.card - q * Nat.choose U.card d) ≤
      ∑ X ∈ L, err X (dec p (enc p X)) := by
    let E := fun X => err X (dec p (enc p X))
    let A := L.filter fun X => E X < h
    let F := fun i => A.filter fun X => enc p X = i
    have small (i : Fin q) : (F i).card ≤ Nat.choose U.card d := by
      have sub : F i ⊆ L := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have good (X) (x : X ∈ F i) : err X (dec p i) < h := by
        obtain ⟨l,e⟩ := Finset.mem_filter.mp x
        have u : E X < h := (Finset.mem_filter.mp l).2
        unfold E at u
        rwa [e] at u
      have b := (radius U m t d hd hm).1 (F i) (dec p i) sub good
      let S := (((F i) ×ˢ (F i)).image fun r => (r.1 \ r.2).card).erase 0
      have ss : S ⊆ Finset.range (d+1) \ {0} := by
        intro j hj
        obtain ⟨ne,r⟩ := Finset.mem_erase.mp hj
        obtain ⟨⟨X,Z⟩,z,rfl⟩ := Finset.mem_image.mp r
        obtain ⟨x,y⟩ := Finset.mem_product.mp z
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (b X x Z y)),by simpa using ne⟩
      have le : S.card ≤ d := by
        have l := Finset.card_le_card ss
        rw [Finset.card_sdiff_of_subset (by simp),Finset.card_range,Finset.card_singleton] at l
        omega
      have mono (k : ℕ) (l : S.card ≤ k) (r : k ≤ d) :
          Nat.choose U.card S.card ≤ Nat.choose U.card k := by
        induction k,l using Nat.le_induction with
        | base => exact le_rfl
        | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
      exact (occupancy U m (F i) sub).trans (mono d le le_rfl)
    have size : A.card ≤ q * Nat.choose U.card d := by
      calc
        _ ≤ (Finset.univ.biUnion F).card := by
          apply Finset.card_le_card
          intro X x
          exact Finset.mem_biUnion.mpr ⟨enc p X,Finset.mem_univ _,Finset.mem_filter.mpr ⟨x,rfl⟩⟩
        _ ≤ ∑ i, (F i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin q, Nat.choose U.card d := Finset.sum_le_sum fun i _ => small i
        _ = _ := by simp
    have r := Finset.card_sdiff_add_card_eq_card (show A ⊆ L from Finset.filter_subset _ _)
    calc
      _ ≤ h * (L \ A).card := Nat.mul_le_mul_left _ (by omega)
      _ = ∑ _X ∈ L \ A, h := by simp [mul_comm]
      _ ≤ ∑ X ∈ L \ A, E X := by
        apply Finset.sum_le_sum
        intro X x
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp x
        exact Nat.le_of_not_lt fun t => b (Finset.mem_filter.mpr ⟨a,t⟩)
      _ ≤ ∑ X ∈ L, E X := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros;omega)
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← mul_assoc] using
    Finset.sum_le_sum (s := P) (fun p _ => bound p)
