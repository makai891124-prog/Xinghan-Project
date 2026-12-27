import ThirteenLock

/-! 单射像已占一半且有一位固定，便恰好是这一半。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {S : List (V → Color)} {β : Bool} {φ ψ : Bits G v x l c' → Bits G v x l c}


theorem fill_bit {X Y : Type} {j : Y} {g : X → Y → Bool}
    {L : List X} {M : List (Y → Bool)} (nd : L.Nodup) (complete : ∀ k, k ∈ M)
    (equal : M.length = 2*L.length) (inj : Function.Injective g) (atBit : ∀ i, g i j = β)
    (σ : Y → Bool) : (∃ i, g i = σ) ↔ σ j = β := by
  constructor
  · rintro ⟨i,rfl⟩
    exact atBit i
  intro h
  let f (i : X) (k : Y) := !(g i k)
  have finj : Function.Injective f := by
    intro a b eq
    apply inj
    funext k
    have := congrFun eq k
    simpa [f] using this
  let T := L.map g ++ L.map f
  have uniq : T.Nodup := by
    refine List.nodup_append.mpr
      ⟨Twin.inject_on_list nd _ (fun _ _ _ _ e => inj e),
       Twin.inject_on_list nd _ (fun _ _ _ _ e => finj e),?_⟩
    intro a m b n eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp n
    have := congrFun eq j
    simp [f,atBit] at this
  have mem : σ ∈ T := by
    apply byContradiction
    intro no
    have sub : σ :: T ⊆ M := fun _ _ => complete _
    have cap := (List.nodup_cons.mpr ⟨no,uniq⟩).length_le_of_subset sub
    simp only [T,List.length_cons,List.length_append,List.length_map] at cap
    omega
  rcases List.mem_append.mp mem with m|m
  · obtain ⟨i,_,e⟩ := List.mem_map.mp m
    exact ⟨i,e⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  simp [f,atBit] at h

theorem Panel.image_bit (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (equal : P.space.length = 2*Q.space.length)
    (inj : Function.Injective φ) (fixed : ∀ i, φ i j = β) (σ : Bits G v x l c) :
    (∃ i, φ i = σ) ↔ σ j = β := by
  let L := switchCube (ids (laneSupport x l) (cut G v).edge c')
  let M := switchCube (ids (laneSupport x l) (cut G v).edge c)
  have nd : L.Nodup := Fixed.cube_nodup (ids_nd _ _ _)
  have total (η) : η ∈ M := Fixed.cube_total (ids_all _ _ _) η
  have eq : M.length = 2*L.length := by
    change (M.map P.start).length = 2*(L.map Q.start).length at equal
    simpa only [List.length_map] using equal
  exact fill_bit nd total eq inj fixed σ

def Panel.throughAll (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  ∀ η, (∃ σ, P.half σ = Q.start η) ∧ (∃ τ, Q.half η = P.start τ)

theorem Panel.through_large (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S)
    (rim : RimLaw (cut G v).edge x) (big : 2*P.space.length = S.length) :
    P.throughAll Q := by
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  have a := P.from_space P (fun _ _ => rfl) u
  have b := P.from_space Q same u
  have opp : mask c u ≠ mask c' u := by
    intro sameBit
    rw [← sameBit] at b
    have more := (a.join b (fun d m n => diff
      ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2))).bound bad ep eq full
    rw [List.length_append] at more
    have := Q.space_pos
    omega
  intro η
  obtain ⟨prev,n⟩ := P.cell_other bad ep eq full big (b.2 _ (Q.start_mem η)).1
    (show mask (Q.start η) u ≠ mask c u from Ne.symm opp)
  exact ⟨prev,P.space_code n⟩

theorem Panel.half_inj (P : Panel G v x l f c) (bad : ¬ DoubleUse G v) :
    Function.Injective P.half :=
  fun {i k} e => encoding_inj _ _ _ (P.send_inj bad (P.space_spec.mp (P.start_mem i)).1
    (P.space_spec.mp (P.start_mem k)).1 e)

theorem Panel.through_code (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c')
    (ok : P.throughAll Q) :
    ∃ φ ψ : Bits G v x l c' → Bits G v x l c,
      P.bothSteps Q φ ψ id ∧ Function.Injective φ ∧ Function.Injective ψ ∧
      (∀ σ, P.leads Q σ ↔ ∃ η, φ η = σ) ∧ (∀ σ, P.comes Q σ ↔ ∃ η, ψ η = σ) := by
  let φ η := Classical.choose (ok η).1
  let ψ η := Classical.choose (ok η).2
  have toQ (η) : P.half (φ η) = Q.start η := Classical.choose_spec (ok η).1
  have toP (η) : Q.half η = P.start (ψ η) := Classical.choose_spec (ok η).2
  refine ⟨φ,ψ,⟨toQ,toP,Q.part_id⟩,?_,?_,?_,?_⟩
  · intro i k h
    exact encoding_inj _ _ _ ((toQ i).symm.trans ((congrArg P.half h).trans (toQ k)))
  · intro i k h
    exact Q.half_inj bad ((toP i).trans ((congrArg P.start h).trans (toP k).symm))
  · intro σ
    constructor
    · intro k
      obtain ⟨hv,pin⟩ := P.half_valid (P.all_live_of_bad bad σ)
      have m := Q.space_spec.mpr ⟨⟨hv,fun u h => (pin u h).trans (same u h).symm⟩,k⟩
      obtain ⟨η,g⟩ := Q.space_code m
      exact ⟨η,P.half_inj bad ((toQ η).trans g.symm)⟩
    rintro ⟨η,rfl⟩
    rw [leads,toQ]
    exact (Q.space_spec.mp (Q.start_mem η)).2
  intro σ
  exact ⟨fun ⟨η,h⟩ => ⟨η,encoding_inj _ _ _ ((toP η).symm.trans h)⟩,
    fun ⟨η,h⟩ => ⟨η,(toP η).trans (congrArg P.start h)⟩⟩

def Panel.two_way (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ tag (cut G v).edge (lanePin x l) c a = some j ∧
    ((P.frame a).ad ∨ ¬P.rSide a) ∧
    (b = d ↔ (P.frame a).ad ∧ P.rSide a) ∧
    (∀ σ, P.leads Q σ ↔ σ j = b) ∧ (∀ σ, P.comes Q σ ↔ σ j = d)

theorem Panel.both_directions (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c')
    (rim : RimLaw (cut G v).edge x) (ok : P.throughAll Q)
    (equal : P.space.length = 2*Q.space.length) : P.two_way Q := by
  obtain ⟨φ,ψ,go,inj,back,toQ,toP⟩ := P.through_code Q bad same ok
  obtain ⟨a,j,b,d,ma,mj,side,spin,outA,inA⟩ := P.same_lock (Q := Q) bad rim go
  exact ⟨a,j,b,d,ma,mj,side,spin,
    fun σ => (toQ σ).trans (P.image_bit Q equal inj outA σ),
    fun σ => (toP σ).trans (P.image_bit Q equal back inA σ)⟩

theorem Panel.quarter_both (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S) (rim : RimLaw (cut G v).edge x)
    (big : 2*P.space.length = S.length) (small : 4*Q.space.length = S.length) :
    P.two_way Q :=
  P.both_directions Q bad same rim (P.through_large Q bad same diff full rim big) (by omega)

end Xinghan.Joint
