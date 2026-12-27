import ThirteenSixteen

/-!
# 共同选向与剩余子立方

给每个自由位一个“需要该位”的判定。若某位有一个方向在当前整个切片上
都不需要，就固定它。终止时每个剩余位的两个方向都在同一个切片内有见证。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {I V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y h : V} {ρ : Bits G v x l c}

theorem thin_slice (L : List I) (a : I → Bool) (requires : (I → Bool) → I → Prop) :
    ∃ (M : List I) (b : I → Bool), M ⊆ L ∧ Frozen L a b ∧
      (∀ x, Frozen M b x → ∀ i ∈ L, requires x i → i ∈ M) ∧
      ∀ i ∈ M, ∀ d, ∃ x, Frozen M b x ∧ x i = d ∧ requires x i := by
  by_cases all : ∀ i ∈ L, ∀ d, ∃ x, Frozen L a x ∧ x i = d ∧ requires x i
  · exact ⟨L,a,fun _ m => m,fun _ _ => rfl,fun _ _ _ m _ => m,all⟩
  obtain ⟨i,h⟩ := not_forall.mp all
  obtain ⟨m,no⟩ := not_imp.mp h
  obtain ⟨d,miss⟩ := not_forall.mp no
  let c := ReturnOrder.set i d a
  have sub : L.erase i ⊆ L := List.erase_subset
  have out : Frozen L a c := fun j o => ReturnOrder.set_off _ _ (fun e => o (e.symm ▸ m))
  have below : (L.erase i).length < L.length := by
    rw [List.length_erase_of_mem m]
    have := List.length_pos_of_mem m
    omega
  obtain ⟨M,b,s,fix,stay,each⟩ := thin_slice (L.erase i) c requires
  refine ⟨M,b,fun _ u => sub (s u),fun j o => ((fix.subset sub) j o).trans (out j o),?_,each⟩
  intro x fr k mk req
  by_cases u : k ∈ L.erase i
  · exact stay x fr k u req
  have eq : k = i := by
    apply byContradiction
    intro ne
    exact u ((List.mem_erase_of_ne ne).mpr mk)
  subst k
  have fc : Frozen (L.erase i) c x := fun j o => ((fr.subset s) j o).trans (fix j o)
  exact (miss ⟨x,fun j o => ((fc.subset sub) j o).trans (out j o),
    (fc i u).trans (ReturnOrder.set_at _ _ _),req⟩).elim
termination_by L.length

/-! 同时固定所有不足十六项的方向。再把奇数见证限制在同一个非空坐标表上。 -/

theorem Setup.short_direction (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (ρ : Bits G v x l c)
    (lt : (fs.flatMap (P.collarAt i)).length < 16) :
    ∃ b, ∀ σ, Frozen P.bc ρ σ → σ i = b → P.net fs σ i = 0 := by
  by_cases yes : ∃ σ, Frozen P.bc ρ σ ∧ σ i = false ∧ P.net fs σ i ≠ 0
  · obtain ⟨σ,s,h,n⟩ := yes
    refine ⟨true,?_⟩
    intro τ t e
    apply byContradiction
    intro m
    exact Nat.not_le.mpr lt (P.pair_sixteen all surface links s t (by simp [h,e]) n m)
  exact ⟨false,fun σ s k => byContradiction fun n => yes ⟨σ,s,k,n⟩⟩

theorem Setup.net_slice (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (ρ : Bits G v x l c) :
    ∃ M α, M ⊆ P.bc ∧ Frozen P.bc ρ α ∧
      (∀ σ, Frozen M α σ → ∀ i ∈ P.bc, i ∉ M → P.net fs σ i = 0) ∧
      ∀ i ∈ M, 16 ≤ (fs.flatMap (P.collarAt i)).length ∧
        ∀ b, ∃ σ, Frozen M α σ ∧ σ i = b ∧ P.net fs σ i ≠ 0 := by
  obtain ⟨M,α,sub,freeze,stay,each⟩ := thin_slice P.bc ρ (fun σ i => P.net fs σ i ≠ 0)
  refine ⟨M,α,sub,freeze,fun σ s i m h => byContradiction fun n => h (stay σ s i m n),?_⟩
  intro i m
  obtain ⟨σ,s,x,n⟩ := each i m false
  obtain ⟨τ,t,y,k⟩ := each i m true
  exact ⟨P.pair_sixteen all surface links (s.subset sub) (t.subset sub)
    (by simp [x,y]) n k,each i m⟩

theorem Setup.odd_slice (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ρ : Bits G v x l c) :
    ∃ M α, M ⊆ P.bc ∧ Frozen P.bc ρ α ∧ M ≠ [] ∧
      (∀ σ, Frozen M α σ → ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 16 →
        P.net fs σ i = 0) ∧
      (∀ σ, Frozen M α σ → ∀ i, P.oddRecord fs σ i → i ∈ M) ∧
      ∀ i ∈ M, 16 ≤ (fs.flatMap (P.collarAt i)).length ∧
        ∀ b, ∃ σ, Frozen M α σ ∧ σ i = b ∧ P.oddRecord fs σ i := by
  have all : ∀ ξ, P.live ξ := fun ξ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  obtain ⟨L,β,sub,fr,zero,long⟩ := P.net_slice all surface links ρ
  obtain ⟨M,α,s,f,h,k⟩ := thin_slice L β (P.oddRecord fs)
  have extend {σ} (o : Frozen M α σ) : Frozen L β σ :=
    fun j e => ((o.subset s) j e).trans (f j e)
  have stay : ∀ σ, Frozen M α σ → ∀ i, P.oddRecord fs σ i → i ∈ M := by
    intro σ o i hit
    refine h σ o i ?_ hit
    apply byContradiction
    intro no
    have := zero σ (extend o) i hit.1 no
    obtain ⟨r,w⟩ := hit.2.2.1
    omega
  refine ⟨M,α,fun _ m => sub (s m),fun j o => ((f.subset sub) j o).trans (fr j o),
    ?_,fun σ o i m lt => zero σ (extend o) i m (fun z => Nat.not_le.mpr lt (long i z).1),
    stay,fun i m => ⟨(long i (s m)).1,k i m⟩⟩
  obtain ⟨i,hit⟩ := P.odd_everywhere bad surface links α
  exact List.ne_nil_of_mem (stay α (fun _ _ => rfl) i hit)

theorem Setup.fourteen_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 16) : DoubleUse G v := by
  apply byContradiction
  intro bad
  obtain ⟨M,α,sub,_,_,_,stay,long⟩ := P.odd_slice bad surface links (fun _ => false)
  obtain ⟨i,hit⟩ := P.odd_everywhere bad surface links α
  exact Nat.not_le.mpr (small i hit.1) (long i (stay α (fun _ _ => rfl) i hit)).1

end Xinghan.Joint
