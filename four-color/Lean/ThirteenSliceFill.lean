import ThirteenBothMajorities

/-! 给定一个坐标，把恰好半数的像补全为该坐标指定的全部行。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}


theorem Panel.fill_at (P : Panel G v x l f c) (nd : M.Nodup) (sub : M ⊆ P.space)
    (half : P.space.length = 2*M.length) {β : Bool}
    (fixed : ∀ σ, P.start σ ∈ M → σ j = β) (σ) :
    P.start σ ∈ M ↔ σ j = β := by
  let T := switchCube P.coordinates
  let g : {d // d ∈ M} → Bits G v x l c :=
    fun d => Classical.choose (P.space_code (sub d.property))
  have read (d) : d.val = P.start (g d) := Classical.choose_spec (P.space_code (sub d.property))
  have inj : Function.Injective g :=
    fun {a b} e => Subtype.ext ((read a).trans ((congrArg P.start e).trans (read b).symm))
  have fix (d) : g d j = β := fixed (g d) ((read d) ▸ d.property)
  have ok : M.attach.Nodup := by
    refine List.Pairwise.of_map (S := Ne) Subtype.val (fun a b h e => h (congrArg Subtype.val e)) ?_
    simpa using (show M.Pairwise Ne from nd)
  have eq : T.length = 2*M.attach.length := by
    change (T.map P.start).length = 2*M.length at half
    simpa only [List.length_map,List.length_attach] using half
  have all (τ) : τ ∈ T := Fixed.cube_total (ids_all _ _ _) _
  refine ⟨fixed σ,fun b => ?_⟩
  obtain ⟨d,rfl⟩ := (fill_bit ok all eq inj fix σ).mpr b
  rw [← read d]
  exact d.property

def Panel.one_third (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.space.length = 2 * Q.space.length ∧
  Q.early.length = 0 ∧ P.early.length = Q.space.length ∧
  (P.traffic Q).length = Q.space.length ∧ (Q.traffic P).length = Q.space.length ∧
  ∃ u j b d, P.locked_rows Q u j b d ∧
    (∀ σ, P.start σ ∈ P.traffic Q ↔ σ j = b) ∧
    (∀ σ, P.start σ ∈ Q.arrivals P ↔ σ j = d) ∧
    (∀ σ, ¬Stuck5 G v x f (P.start σ) ↔ σ j = !b) ∧
    P.spectrum (oneBit j) = SignCube.sigma true (!b) * P.zeroMode ∧
    0 < P.zeroMode ∧
    (∀ t, P.spectrum t ≠ 0 ↔ t = (fun _ => false) ∨ t = oneBit j)

theorem Panel.exit_mode (P : Panel G v x l f c) {β : Bool}
    (slice : ∀ σ, ¬Stuck5 G v x f (P.start σ) ↔ σ j = β) :
    P.spectrum (oneBit j) = SignCube.sigma true β * P.zeroMode ∧
    0 < P.zeroMode ∧
    (∀ t, P.spectrum t ≠ 0 ↔ t = (fun _ => false) ∨ t = oneBit j) := by
  obtain ⟨i,b,law,mode⟩ := P.fixed_signal slice
  have eq (σ : Bits G v x l c) : σ j = β ↔ σ i = b := (slice σ).symm.trans (law σ)
  have same : β = b := (eq (fun _ => β)).mp rfl
  subst b
  have ji : i = j := by
    apply byContradiction
    intro ne
    have h := (eq (fun k => if k = j then β else !β)).mp (by simp)
    simp [ne] at h
  exact ji ▸ mode

theorem Panel.third_case (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x)
    (ratio : P.space.length = 2*Q.space.length) (ep : P.early.length = Q.space.length)
    (eq : Q.early.length = 0) (s : (P.traffic Q).length = Q.space.length)
    (t : (Q.traffic P).length = Q.space.length) : P.one_third Q := by
  have pos := Q.space_pos
  obtain ⟨u,j,b,d,k⟩ := P.common_slice Q rim (by omega) (by omega)
  have start := P.fill_at (P.traffic_nd Q) List.filter_sublist.subset (by omega) k.2.2.2.2.1
  have stop := P.fill_at (Q.arrivals_nd P) (Q.arrivals_sub P)
    (by rw [arrivals,List.length_map]; omega) k.2.2.2.2.2
  have split := P.split_rows Q
  have n : P.elsewhere Q = [] := List.length_eq_zero_iff.mp (by omega)
  have law (σ) : ¬Stuck5 G v x f (P.start σ) ↔ σ j = !b := by
    have h : Stuck5 G v x f (P.start σ) ↔ P.start σ ∈ P.traffic Q := by
      rw [P.traffic_spec Q]
      refine ⟨fun h => ⟨P.start_mem σ,h,?_⟩,fun a => a.2.1⟩
      apply byContradiction
      intro no
      have := (P.else_spec Q).mpr ⟨P.start_mem σ,h,no⟩
      rw [n] at this
      contradiction
    rw [h,start]
    exact ⟨Bool.eq_not_of_ne,by intro z; simp [z]⟩
  exact ⟨ratio,eq,ep,s,t,u,j,b,d,k,start,stop,law,P.exit_mode law⟩

end Xinghan.Joint
