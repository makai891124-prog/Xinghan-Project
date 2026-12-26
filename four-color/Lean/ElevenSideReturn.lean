import ElevenSideRegion

/-!
# 时间回返与同时重新标定

若一条交界边同时邻接两类点，空间分区相同而时间同侧性相反，
重新标定恰好改变其中一方。替换输出的 AD 位后，整张表仍为单射。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Fixed (runRole runHit)
open Xinghan.Ten (stamp)

theorem Setup.ad_stay_all (P : Setup G v x l f c) (h : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l) :
    P.last σ u = P.start σ u ↔
      ((stamp (P.history σ u) 0 ↔ stamp (P.history σ u) 7) ↔ runHit G v x f (P.half σ) 4 u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have step : Roles.Step (P.history σ u 9) (runRole G v x f (P.half σ) 5 u)
      (runHit G v x f (P.half σ) 4 u) :=
    Fixed.role5_step P.wheel hd (Twin.chart_of_same ch sd) h.2 u 4 (by decide)
  have first : f (P.history σ u 0) = P.start σ u := P.history_ink h 0 (by decide) _
  have last : f (runRole G v x f (P.half σ) 5 u) = P.last σ u :=
    (ite_eq_left m).symm
  have nd (k) (eq : P.history σ u 0 = k) (bk : (f k).1 = (f B).1) : False := by
    rw [eq] at first
    exact ad ((congrArg Prod.fst first.symm).trans bk)
  have old : P.history σ u 0 = A ∨ P.history σ u 0 = D := by
    cases eq : P.history σ u 0 with
    | A => exact Or.inl rfl
    | D => exact Or.inr rfl
    | B => exact (nd B eq rfl).elim
    | C => exact (nd C eq P.pair.symm).elim
  have clock := (P.ad_clock h ad m).1
  have prev : AC (P.history σ u 9) := by
    have db : P.history σ u 0 = B ↔ P.history σ u 9 = D := (clock 9).1
    have bc : P.history σ u 0 = C ↔ P.history σ u 9 = B := (clock 9).2
    unfold AC
    cases w : P.history σ u 9 <;> simp_all only [or_true,true_or] <;>
      rcases old with g|g <;> simp [g] at db bc
  have k : P.history σ u 9 = C ↔ stamp (P.history σ u) 7 := (clock.marks 7).1
  have eq : ∀ a b, f a = f b ↔ a = b := fun _ _ => ⟨fun t => ch.separate t,congrArg f⟩
  rw [← last,← first,eq,← k,ac_transition step prev]
  change (_ = _) ↔ (((P.history σ u 0 = D) ↔ _) ↔ _)
  rcases old with g|g <;> rcases prev with j|j <;>
    rw [g] <;> rw [j] at step ⊢ <;> unfold Roles.Step at step <;> split at step <;>
    simp [Shadow.rev] at step <;> simp [step]


theorem Setup.reset_return (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l) :
    P.start (P.resetSide σ) u = P.start (P.resetSide τ) u ↔ P.last σ u = P.last τ u := by
  have a := P.reset_eq hs ad m
  have b := P.reset_eq ht ad m
  have c₁ := P.ad_stay_all hs ad m
  have c₂ := P.ad_stay_all ht ad m
  have d := P.last_hit hs ht m
  change P.last σ u = P.start σ u ↔ (P.alignedAt σ u ↔ _) at c₁
  change P.last τ u = P.start τ u ↔ (P.alignedAt τ u ↔ _) at c₂
  have old₁ := P.ad_two ad σ
  have old₂ := P.ad_two ad τ
  have new₁ := P.ad_two ad (P.resetSide σ)
  have new₂ := P.ad_two ad (P.resetSide τ)
  have last₁ := P.ad_two ad (P.out σ)
  have last₂ := P.ad_two ad (P.out τ)
  rw [P.out_exact hs] at last₁
  rw [P.out_exact ht] at last₂
  grind only

noncomputable def Setup.adjusted (P : Setup G v x l f c) (σ : Bits G v x l c) : Bits G v x l c :=
  fun k => if k ∈ P.bc then P.out σ k else P.resetSide σ k

theorem Setup.adjusted_bit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (i : K G v x l c) : P.adjusted σ i = P.adjusted τ i ↔ P.out σ i = P.out τ i := by
  unfold Setup.adjusted
  split
  · rfl
  next off =>
    obtain ⟨u,no,tagged⟩ := represented i
    have ad : mask c u ≠ (f B).1 := by
      intro h
      exact off (P.bc_iff.mpr ⟨u,by simp [Setup.owner,h,tagged]⟩)
    have eq := P.reset_return hs ht ad (Fixed.laneSupport x l u no)
    rw [← P.out_exact hs,← P.out_exact ht,P.bit_eq tagged,P.bit_eq tagged] at eq
    exact eq

theorem Setup.adjusted_inj (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (eq : P.adjusted σ = P.adjusted τ) : σ = τ :=
  P.out_inj hs ht (funext fun i => (P.adjusted_bit hs ht i).mp (congrFun eq i))

theorem Setup.adjusted_onto (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ) (σ : Bits G v x l c) :
    ∃ τ, P.adjusted τ = σ := by
  have full := Fixed.cube_total P.key_mem
  obtain ⟨t,_,eq⟩ := Twin.closed_onto (g := P.adjusted) (Fixed.cube_nodup P.key_nd)
    (Nat.le_refl _) (fun _ _ => full _) (fun i _ j _ => P.adjusted_inj (all i) (all j)) (full σ)
  exact ⟨t,eq⟩

theorem Setup.reset_coil (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (step : P.innerStep fs σ i y z) :
    ∃ a b, P.alignedAt σ a ∧ ¬ P.alignedAt σ b ∧
      (cut G v).edge a y ∧ (cut G v).edge z a ∧ (cut G v).edge b y ∧ (cut G v).edge z b ∧
      (CyclicFace fs a y z ∨ CyclicFace fs a z y) ∧
      (CyclicFace fs b y z ∨ CyclicFace fs b z y) ∧
      (P.start (P.resetSide σ) a = P.start σ a ↔ P.rSide y) ∧
      (P.start (P.resetSide σ) b = P.start σ b ↔ ¬ P.rSide y) := by
  obtain ⟨my,mz,⟨a,same,oa,face⟩,b,opp,ob,face'⟩ := step
  have edge {a u w} (m : CyclicFace fs a u w) :
      (cut G v).edge a u ∧ (cut G v).edge w a := by
    rcases m with m|m|m
    · obtain ⟨p,_,q⟩ := surface.1 _ m; exact ⟨p,q⟩
    · obtain ⟨_,p,q⟩ := surface.1 _ m; exact ⟨q,p⟩
    · obtain ⟨p,q,_⟩ := surface.1 _ m; exact ⟨q,p⟩
  have both : (cut G v).edge a y ∧ (cut G v).edge z a := by
    rcases face with m|m
    · exact edge m
    · obtain ⟨p,q⟩ := edge m; exact ⟨(cut G v).symm q,(cut G v).symm p⟩
  have both' : (cut G v).edge b y ∧ (cut G v).edge z b := by
    rcases face' with m|m
    · exact edge m
    · obtain ⟨p,q⟩ := edge m; exact ⟨(cut G v).symm q,(cut G v).symm p⟩
  obtain ⟨by',zb⟩ := both'
  obtain ⟨ay,za⟩ := both
  have ad : mask c a ≠ (f B).1 := fun h => oa (P.owners_along mz za h)
  have bd : mask c b ≠ (f B).1 := fun h => ob (P.owners_along mz zb h)
  have e := P.region_same ((P.pass_inside my mz).step (.inl za) (.inl ad))
  have d := P.region_same ((P.pass_inside my mz).step (.inl zb) (.inl bd))
  refine ⟨a,b,same,opp,ay,za,by',zb,face,face',?_,?_⟩
  · rw [P.reset_eq hs ad (P.finite.2 _ _ ay).1,e]
    simp [same]
  · rw [P.reset_eq hs bd (P.finite.2 _ _ by').1,d]
    simp [opp]

theorem Setup.reset_inner_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    (fix : P.resetSide σ = σ) : P.innerSum fs σ i true = 0 := by
  apply P.inner_exact hs surface
  refine ⟨fun _ => 0,?_⟩
  intro y z step
  obtain ⟨a,b,_,_,_,_,_,_,_,_,m,n⟩ := P.reset_coil hs surface step
  rw [fix] at m n
  exact ((n.mp rfl) (m.mp rfl)).elim

end Xinghan.Joint
