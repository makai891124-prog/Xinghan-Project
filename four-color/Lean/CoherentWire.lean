import CoherentTrap
import CoherentFreeze

/-!
# 一个互达终区中的真实激活边

单点异步更新只改变下一份起点的一个分量。任意实际激活都比较同一张图上
两份真实的十步记录。即使不检查终区外的影响，终区内部的层号与朝向相容
也足以推出共同不动点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.CoherentTrap (Edge Walk Reach fire)

section

variable {I : Type} {L : List I} {F : (I → Bool) → I → Bool}
  {T : (I → Bool) → Prop} {rank : I → Nat} {phase a : I → Bool} {i j : I} {b d : Bool}

def LocalRanked (L : List I) (F : (I → Bool) → I → Bool) (T : (I → Bool) → Prop)
    (rank : I → Nat) (phase : I → Bool) : Prop :=
  ∀ i b j d, Edge L F T i b j d →
    rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j))

theorem LocalRanked.path (ok : LocalRanked L F T rank phase) (h : Walk L F T i b j d) :
    rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j)) := by
  induction h with
  | edge h => exact ok _ _ _ _ h
  | join _ _ left right =>
    rcases left with h|⟨h,p⟩ <;> rcases right with e|⟨e,q⟩
    · exact .inl (Nat.lt_trans h e)
    · exact .inl (e ▸ h)
    · exact .inl (h.symm ▸ e)
    · exact .inr ⟨h.trans e,p.trans q⟩

theorem LocalRanked.exclude (ok : LocalRanked L F T rank phase)
    (h : Walk L F T i b i (!b)) : False := by
  have eq := ((ok.path h).resolve_left (Nat.lt_irrefl _)).2
  cases b <;> cases e : phase i <;> simp [e] at eq

theorem clash_of_walk (rank : I → Nat) (phase : I → Bool) (h : Walk L F T i b i (!b)) :
    ∃ i b j d, Edge L F T i b j d ∧ Incompatible rank phase i b j d := by
  apply byContradiction
  intro no
  have ok : LocalRanked L F T rank phase :=
    fun i b j d e => byContradiction fun bad => no ⟨i,b,j,d,e,bad⟩
  exact ok.exclude h

theorem local_fixed (init : ∃ x, T x) (fr : ∀ x, T x → Frozen L a x)
    (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i))
    (ok : LocalRanked L F T rank phase) :
    ∃ x, T x ∧ ∀ i ∈ L, F x i = x i := by
  apply byContradiction
  intro no
  obtain ⟨_,_,_,path⟩ := CoherentTrap.negative L F a T init fr closed
    (fun x hx sat => no ⟨x,hx,sat⟩)
  exact ok.exclude path

end

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {a σ : Bits G v x l c} {T : Bits G v x l c → Prop}
  {L : List (K G v x l c)} {i j : K G v x l c} {b d : Bool}


/-- 同一次异步更新同时见证初态的单分量差异、目标分量的实际激活和十步来源。 -/
def Setup.ActiveWire (P : Setup G v x l f c) (L : List (K G v x l c))
    (a : Bits G v x l c) (T : Bits G v x l c → Prop)
    (i : K G v x l c) (b : Bool) (j : K G v x l c) (d : Bool) :=
  i ∈ L ∧ j ∈ L ∧ i ∈ P.bc ∧ j ∈ P.bc ∧
    ∃ σ, let τ := fire P.out σ i
         T σ ∧ T τ ∧ Frozen L a σ ∧ Frozen L a τ ∧ P.live σ ∧ P.live τ ∧
         (∀ k, k ≠ i → σ k = τ k) ∧ σ i = b ∧ σ i ≠ τ i ∧
         P.out σ j = d ∧ P.out σ j ≠ P.out τ j ∧ (i = j ∨ σ j = P.out σ j) ∧
         (∀ z, P.start σ z ≠ P.start τ z ↔ i.val z) ∧
         ∀ u, j.val u → P.last σ u ≠ P.last τ u ∧
           ∃ z, i.val z ∧ ReturnFront.Relay G v x l f (P.start σ) (P.start τ) z u

theorem Setup.active_wire_iff (P : Setup G v x l f c) (bc : L ⊆ P.bc)
    (fr : ∀ σ, T σ → Frozen L a σ) (live : ∀ σ, T σ → P.live σ) :
    P.ActiveWire L a T i b j d ↔ Edge L P.out T i b j d := by
  constructor
  · rintro ⟨mi,mj,_,_,s,hs,ht,_,_,_,_,_,eq,ne,out,change,old,_⟩
    exact ⟨mi,mj,s,hs,ht,eq,by rwa [fire,ReturnOrder.set_at] at ne,out,change,old⟩
  · rintro ⟨mi,mj,s,hs,ht,eq,ne,out,change,old⟩
    let t := fire P.out s i
    have diff : s i ≠ t i := by rwa [show t i = P.out s i from ReturnOrder.set_at _ _ _]
    have off : ∀ k, k ≠ i → s k = t k := fun k e => (ReturnOrder.set_off _ _ e).symm
    have src := P.single_source off diff
    have ls := live _ hs
    have lt := live _ ht
    refine ⟨mi,mj,bc mi,bc mj,s,hs,ht,fr _ hs,fr _ ht,ls,lt,off,eq,diff,out,change,old,src,?_⟩
    intro u mem
    have fin : P.last s u ≠ P.last t u := by
      rw [← P.out_exact ls,← P.out_exact lt]
      exact fun same => change ((P.bit_eq (BitFiber.tag_of_mem j mem)).mp same)
    obtain ⟨z,e,path⟩ := ReturnFront.ten_source fin
    exact ⟨fin,z,(src z).mp e,path⟩

theorem Setup.wire_of_active (P : Setup G v x l f c)
    (h : P.ActiveWire L a T i b j d) : P.Wire L a i b j d := by
  obtain ⟨mi,mj,bi,bj,s,_,_,fr,ft,ls,lt,off,eq,ne,out,diff,_,src,target⟩ := h
  exact ⟨mi,mj,bi,bj,s,_,fr,ft,ls,lt,off,eq,ne,out,diff,src,target⟩

theorem Setup.active_route (P : Setup G v x l f c) (bc : L ⊆ P.bc)
    (fr : ∀ σ, T σ → Frozen L a σ) (live : ∀ σ, T σ → P.live σ)
    (h : Walk L P.out T i b j d) : P.Route L a i b j d := by
  induction h with
  | edge e => exact .edge (P.wire_of_active ((P.active_wire_iff bc fr live).mpr e))
  | join _ _ left right => exact .join left right

/-- 任意初态都能进入同一对照图上的一个互达终区。负闭路见证只取该终区中的实际激活。 -/
theorem Setup.trap_route (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (sub : P.core ⊆ L) (bc : L ⊆ P.bc) (start : Frozen L a σ)
    (no : ∀ s, Frozen L a s → ¬ P.exitAt s) :
    ∃ T : Bits G v x l c → Prop, (∃ y, T y) ∧ (∀ s, T s → Frozen L a s) ∧
      (∀ s, T s → ∀ i ∈ L, T (fire P.out s i)) ∧
      (∀ s, T s → Reach L P.out σ s) ∧ (∀ s, T s → ∀ t, T t → Reach L P.out s t) ∧
      (∀ s, T s → P.live s) ∧
      (∀ i b j d, Edge L P.out T i b j d ↔ P.ActiveWire L a T i b j d) ∧
      ∃ i ∈ L, ∃ b, Walk L P.out T i b i (!b) ∧ P.Route L a i b i (!b) := by
  obtain ⟨U,init,fr,closed,reach,conn⟩ := CoherentTrap.terminal L P.out a σ start
  have live (s) (h : U s) : P.live s :=
    byContradiction fun stop => no s (fr _ h) (P.exit_of_dead stop)
  have miss (s) (h : U s) (same : ∀ i ∈ L, P.out s i = s i) : False := by
    obtain ⟨k,mk,ne⟩ := P.core_flip disk (live s h)
    exact ne (same _ (sub mk))
  obtain ⟨i,mi,b,path⟩ := CoherentTrap.terminal_negative L P.out U init closed conn miss
  exact ⟨U,init,fr,closed,reach,conn,live,fun _ _ _ _ => (P.active_wire_iff bc fr live).symm,
    i,mi,b,path,P.active_route bc fr live path⟩


/-- 在任一非空异步闭集，仅检查集合内实际激活边的标定即可推出出口。 -/
theorem Setup.local_wire_exit (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (sub : P.core ⊆ L) (bc : L ⊆ P.bc)
    (init : ∃ s, T s) (fr : ∀ s, T s → Frozen L a s)
    (closed : ∀ s, T s → ∀ i ∈ L, T (fire P.out s i))
    (rank : K G v x l c → Nat) (phase : Bits G v x l c)
    (check : ∀ i b j d, P.ActiveWire L a T i b j d →
      rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j))) :
    ∃ s, T s ∧ P.exitAt s := by
  apply byContradiction
  intro no
  have live (s) (h : T s) : P.live s :=
    byContradiction fun stop => no ⟨s,h,P.exit_of_dead stop⟩
  have ok : LocalRanked L P.out T rank phase :=
    fun i b j d e => check i b j d ((P.active_wire_iff bc fr live).mpr e)
  obtain ⟨s,h,same⟩ := local_fixed init fr closed ok
  obtain ⟨k,mk,ne⟩ := P.core_flip disk (live s h)
  exact ne (same _ (sub mk))

/-- 在无法双重复用的反设下，先固定终区，再任取标定。每张阻挡表都由该终区内
    的一条真实激活边命中。 -/
theorem Setup.trap_clash (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (sub : P.core ⊆ L) (bc : L ⊆ P.bc) (start : Frozen L a σ)
    (bad : ¬ DoubleUse G v) :
    ∃ T : Bits G v x l c → Prop, (∃ y, T y) ∧ (∀ s, T s → Frozen L a s) ∧
      (∀ s, T s → ∀ i ∈ L, T (fire P.out s i)) ∧
      (∀ s, T s → Reach L P.out σ s) ∧ (∀ s, T s → ∀ t, T t → Reach L P.out s t) ∧
      (∃ i ∈ L, ∃ b, Walk L P.out T i b i (!b) ∧ P.Route L a i b i (!b)) ∧
      ∀ rank phase, Sieve.hit (P.badEvents L rank phase) Clauses.Fires a ∧
        ∃ i b j d, P.ActiveWire L a T i b j d ∧ Incompatible rank phase i b j d := by
  obtain ⟨U,init,fr,closed,reach,conn,_,link,i,m,b,path,route⟩ :=
    P.trap_route disk sub bc start (fun _ _ win => bad (P.wins win))
  refine ⟨U,init,fr,closed,reach,conn,⟨i,m,b,path,route⟩,?_⟩
  intro rank phase
  obtain ⟨k,g,j,d,h,fail⟩ := clash_of_walk rank phase path
  have actual := (link _ _ _ _).mp h
  exact ⟨(P.badEvents_iff bc).mpr ⟨k,g,j,d,P.wire_of_active actual,fail⟩,k,g,j,d,actual,fail⟩

end Xinghan.Joint
