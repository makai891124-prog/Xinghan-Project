import ThirteenDoors

/-! 长度不足十八时，若两种方向各有外项，外侧两个 A 入口必须交换根区。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ ξ η : Bits G v x l c}

theorem Setup.budget_ports (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (fill : TriangleSpan (cut G v).edge)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length <
      6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs + 6) :
    P.twoDoors fs σ i ∧
    ∃ b, (∀ j, P.ext j b) ∧
      Link (cut G v).edge (P.start σ) (f A) (f C) (x s) b ∧
      Link (cut G v).edge (P.start τ) (f A) (f C) (x p) b := by
  have cap := P.outer_reserve (all σ) (all _) (all τ) surface go go' same same' diff
  have sm : P.reserves fs σ τ i < 3 := by omega
  have anchor := P.outer_anchor all surface links go go' same same' diff nz nz' sm
  have min' := P.spare_twice all surface links go go' diff nz nz'
  have toll := P.outer_account (all σ) (all _) (all τ) surface go go' same same' diff
  have forced {a} (door : P.door fs σ i a) : P.reserve σ τ i a := by
    obtain ⟨out,old,u,g⟩ := door
    have a0 : ¬ stamp (P.history σ a) 0 := fun h => by
      exact nomatch P.chart.separate (((P.initial_d (all σ)).mp h).symm.trans old)
    apply byContradiction
    intro n
    have idle : P.idle σ τ i a :=
      ⟨a0,n,.inl (P.outside_on (all σ) surface fill anchor g out)⟩
    have := (P.flagCount_one (P.idle σ τ i) (all σ) surface g idle).1
    omega
  obtain ⟨a,b,da,db,pa,sb,ne⟩ := P.from_both all surface links nz
  obtain ⟨v,ga⟩ := da.2.2
  obtain ⟨w,gb⟩ := db.2.2
  have only (u) (d : P.door fs σ i u) : u = a ∨ u = b := by
    obtain ⟨t,g⟩ := d.2.2
    apply or_iff_not_imp_left.mpr
    intro ua
    exact byContradiction fun ub => (Int.not_le.mpr sm)
      (P.three_flags (all σ) surface (P.reserve σ τ i) ga gb g
        (forced da) (forced db) (forced d) ne (Ne.symm ua) (Ne.symm ub))
  have reach := P.along_link sb (fun _ _ => rfl)
  exact ⟨⟨a,b,da,db,pa,sb,ne,only⟩,b,
    P.ext_anchor (all σ) surface fill anchor gb db.1,reach,
    ((forced db).resolve_left (fun e => P.ac_disjoint (all σ) e.1 reach)).1⟩

theorem Setup.tight_ports (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (fill : TriangleSpan (cut G v).edge)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length < 18) :
    P.twoDoors fs σ i ∧
    ∃ b, (∀ j, P.ext j b) ∧
      Link (cut G v).edge (P.start σ) (f A) (f C) (x s) b ∧
      Link (cut G v).edge (P.start τ) (f A) (f C) (x p) b := by
  exact P.budget_ports all surface links go go' same same' diff fill nz nz' (by omega)

/-!
# 两个入口的分离

在同一张图上保留外部某份实现的 p、s 两条前缀，将内部换成待检验的实现。
若有从一门到另一门的内部 AC 路，拼接后 p 和 s 相通。
允许路任意折返，不需要它简单。
-/

theorem Setup.door_step (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (current : Frozen P.bc ρ ξ)
    (ea : P.ext i a) (nb : ¬ P.ext i b) (ab : (cut G v).edge a b)
    (ac : Two (P.start ξ) (f A) (f C) a) : P.door fs σ i a := by
  have m : P.owner b = some i := byContradiction fun h => nb (P.extend_out ea ab h)
  obtain ⟨d,g⟩ := P.contact_gate surface links (P.ext_out ea) (P.ext_next ea) m ab
  have ad := (P.actual_gate surface g).1
  refine ⟨ea,?_,d,g⟩
  rw [P.frozen_ad same current ad]
  exact (P.ad_two ad ξ).resolve_right fun h => by
    rcases ac with m|m <;> exact nomatch P.chart.separate (h.symm.trans m)

theorem Setup.seal_two (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (doors : P.twoDoors fs σ i)
    (outside : ∀ a, P.ext i a → P.start η a = P.start σ a)
    (da : P.door fs σ i a) (db : P.door fs σ i b)
    (link : Link (cut G v).edge (P.start η) (f A) (f C) a b) : a = b := by
  obtain ⟨u,w,_,_,front,back,_,only⟩ := doors
  have left := P.along_link front outside
  have right := P.along_link back outside
  rcases only _ da with rfl|rfl <;> rcases only _ db with rfl|rfl
  · rfl
  · exact (P.ac_disjoint (all η) (left.append link) right).elim
  · exact (P.ac_disjoint (all η) left (right.append link)).elim
  · rfl

theorem Setup.no_transfer (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (doors : P.twoDoors fs σ i)
    (same : Frozen P.bc ρ σ) (current : Frozen P.bc ρ ξ)
    (agree : ∀ a, P.ext i a → P.start η a = P.start ξ a)
    (path : runHit G v x f (P.start ξ) 0 b) (out : P.ext i b) :
    runHit G v x f (P.start η) 0 b := by
  obtain ⟨χ,left,right⟩ := P.paste_ext i σ ξ
  let T := fun u => Link (cut G v).edge (P.start η) (f A) (f C) (x p) u
  let R := fun a b => Link (cut G v).edge (P.start χ) (f A) (f C) a b
  have at_door {w} (d : P.door fs σ i w) : Two (P.start χ) (f A) (f C) w :=
    .inl ((left w d.1).trans d.2.1)
  have through {k} (walk : Link (cut G v).edge (P.start ξ) (f A) (f C) (x p) k) :
      (P.ext i k ∧ T k) ∨ (¬ P.ext i k ∧ ∃ w, P.door fs σ i w ∧ T w ∧ R w k) := by
    induction walk with
    | start ok =>
      have e := P.p_ext i
      exact .inl ⟨e,Walk.start (by unfold Two; rw [agree _ e]; exact ok)⟩
    | @step u z prev e ok ih =>
      have edge := Reduction.undirect e
      by_cases extz : P.ext i z
      · left
        refine ⟨extz,?_⟩
        rcases ih with ⟨_,path⟩|⟨nu,w,d,t,r⟩
        · exact Walk.step path e (by unfold Two; rw [agree _ extz]; exact ok)
        have dz := P.door_step surface links same current extz nu ((cut G v).symm edge) ok
        have eq := P.seal_two all doors left d dz (Walk.step r e (at_door dz))
        exact eq ▸ t
      right
      refine ⟨extz,?_⟩
      have cz : Two (P.start χ) (f A) (f C) z :=
        by unfold Two; rw [right _ extz]; exact ok
      rcases ih with ⟨eu,t⟩|⟨_,w,d,t,r⟩
      · have du := P.door_step surface links same current eu extz edge prev.ends
        exact ⟨u,du,t,Walk.step (Walk.start (at_door du)) e cz⟩
      exact ⟨w,d,t,Walk.step r e cz⟩
  exact ((through path).resolve_right fun h => h.1 out).2

/-! 只需一个背景给出两个分离入口。在整个冻结切片中，翻动该位都无法改变外部的 p 可达性。 -/

theorem Setup.ext_constant (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    {L : List (K G v x l c)} (sub : L ⊆ P.bc)
    (doors : ∀ i ∈ L, ∃ ξ, Frozen P.bc ρ ξ ∧ P.twoDoors fs ξ i)
    (s : Frozen L ρ σ) (t : Frozen L ρ τ)
    (out : ∀ i ∈ L, P.ext i a)
    (reach : runHit G v x f (P.start σ) 0 a) : runHit G v x f (P.start τ) 0 a := by
  let U := fun ξ => Frozen L ρ ξ ∧ runHit G v x f (P.start ξ) 0 a
  have move (ξ) (u : U ξ) (i) (m : i ∈ L) : U (toggleAt i ξ) := by
    obtain ⟨w,fr,d⟩ := doors i m
    refine ⟨fun j o => (ReturnOrder.set_off _ _ (fun e : j = i => o (e.symm ▸ m))).trans (u.1 j o),
      P.no_transfer all surface links d fr (u.1.subset sub) ?_ u.2 (out i m)⟩
    intro b eb
    exact (P.outer_common_color (sub m) ξ (P.ext_out eb)).symm
  exact (toggle_spans move (show U σ from ⟨s,reach⟩) (fun j o => (t j o).trans (s j o).symm)).2

def Setup.separates (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ : Bits G v x l c) (L : List (K G v x l c)) (i : K G v x l c) :=
  ∃ σ τ b, Frozen L ρ σ ∧ Frozen L ρ τ ∧ P.twoDoors fs σ i ∧
    (∀ j, P.ext j b) ∧
    Link (cut G v).edge (P.start σ) (f A) (f C) (x s) b ∧
    Link (cut G v).edge (P.start τ) (f A) (f C) (x p) b

theorem Setup.no_separating_family (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    {L : List (K G v x l c)} (sub : L ⊆ P.bc)
    (each : ∀ i ∈ L, P.separates fs ρ L i) : L = [] := by
  have plan : ∀ i ∈ L, ∃ ξ, Frozen P.bc ρ ξ ∧ P.twoDoors fs ξ i := by
    intro i m
    obtain ⟨σ,_,_,s,_,d,_⟩ := each i m
    exact ⟨σ,s.subset sub,d⟩
  cases L with
  | nil => rfl
  | cons h l =>
    obtain ⟨σ,τ,b,u,v,_,out,back,front⟩ := each h List.mem_cons_self
    exact (P.ac_disjoint (all σ) (P.ext_constant all surface links sub plan v u
      (fun j _ => out j) front) back).elim

theorem Setup.separates_short (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    {L : List (K G v x l c)} (sub : L ⊆ P.bc)
    (same : Frozen L ρ σ) (same' : Frozen L ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length < 18) :
    P.separates fs ρ L i := by
  have s := same.subset sub
  have t := same'.subset sub
  have go : P.out σ i ≠ σ i := fun e => nz (P.net_zero fs e)
  have go' : P.out τ i ≠ τ i := fun e => nz' (P.net_zero fs e)
  have zero : P.innerSum fs σ i true = 0 := by
    apply byContradiction
    intro n
    have := P.inner_pair_eighteen all surface links fill go go' s t diff n
    omega
  have := P.inner_rigid (all σ) (all τ) surface go go' s t
  have := P.integer_balance (all σ) surface go true
  have := P.integer_balance (all τ) surface go' true
  obtain ⟨doors,b,ext,back,front⟩ := P.tight_ports all surface links go go' s t diff fill
    (by omega) (by omega) small
  exact ⟨σ,τ,b,same,same',doors,ext,back,front⟩

/-! 任意给定其余所有位的值，能同时使全部不足十八项的净量为零。 -/

theorem Setup.solve_short (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (ρ : Bits G v x l c) {L : List (K G v x l c)} (sub : L ⊆ P.bc)
    (small : ∀ i ∈ L, (fs.flatMap (P.collarAt i)).length < 18) :
    ∃ σ, Frozen L ρ σ ∧ ∀ i ∈ L, P.net fs σ i = 0 := by
  obtain ⟨M,σ,s,fr,inside,each⟩ := thin_slice L ρ (fun ξ i => P.net fs ξ i ≠ 0)
  have ss : M ⊆ P.bc := fun _ m => sub (s m)
  have empty : M = [] := by
    apply P.no_separating_family (ρ := σ) all surface links ss
    intro i m
    obtain ⟨ξ,h,x,q⟩ := each i m false
    obtain ⟨η,k,y,t⟩ := each i m true
    exact P.separates_short all surface links fill ss h k (by simp [x,y]) q t (small i (s m))
  refine ⟨σ,fr,?_⟩
  intro i m
  apply byContradiction
  intro n
  exact List.ne_nil_of_mem (inside σ (fun _ _ => rfl) i m n) empty

noncomputable def Setup.short16 (P : Setup G v x l f c) (fs : List (Ten.Face V)) :=
  P.bc.filter fun i => decide ((fs.flatMap (P.collarAt i)).length < 18)

theorem Setup.sixteen_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (small : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 18) : DoubleUse G v := by
  apply byContradiction
  intro bad
  obtain ⟨σ,_,zero⟩ := P.solve_short (P.all_live_of_bad bad) surface links fill
    (fun _ => false) (fun _ m => m) small
  obtain ⟨i,m,_,⟨r,h⟩,_⟩ := P.odd_everywhere bad surface links σ
  have := zero i m
  omega

end Xinghan.Joint
