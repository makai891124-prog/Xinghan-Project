import ExitCut
namespace Xinghan.RoughLift
open Surgery CutRange HardCluster Filter Finset
open scoped Classical

def Rough (a b q : ℕ) := Squarefree q ∧ q % 2 = 1 ∧ ∀ d ∈ q.primeFactors, q^a < d^b

def Gate (a b n r : ℕ) :=
  n+3 ≤ r ∧ (r-n).Prime ∧ Rough a b (r+n)

/-- Positive mass of prime inputs at each fixed shift, before any
graph conditions or exceptional deletions are imposed. -/
def Abundance (a b : ℕ) := ∀ n, ∀ᶠ X : ℕ in atTop, Enough (Gate a b n) X 3

theorem pick {a b n : ℕ} (raw : Abundance a b)
    {V : ℕ → Prop} (h : Typical V) (B : ℕ) :
    ∃ r > B, V r ∧ Gate a b n r := by
  obtain ⟨X,hx,hy,hz⟩ := ((raw n).and ((h 3).and (eventually_ge_atTop (B+1)))).exists
  by_contra! fail
  have ct : Surgery.mass (Gate a b n) X ≤ (failures V X).card := by
    apply card_le_card
    intro r hr
    have ⟨g,k⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨g,fun v => fail r (by have := (mem_Ico.mp g).1; omega) v k⟩
  exact hy.not_ge (hx.trans (Nat.mul_le_mul_right _ ct))

/-- The modified predicate is generated using at most one extra entry per target.
Entries for targets already live are unnecessary. -/
def added (P : ℕ → Prop) (r : ℕ → ℕ) (q : ℕ) :=
  ∃ n, ¬Live P n ∧ q = r n + n

def augment (P : ℕ → Prop) (r : ℕ → ℕ) (q : ℕ) := P q ∨ added P r q

variable {a b m K : ℕ} {r : ℕ → ℕ}
def clean (a b m : ℕ) (r : ℕ → ℕ) :=
  ∀ n, 2*m < r n - n ∧ Live (trimmed m) (r n) ∧ Gate a b n (r n)

theorem all_live (u : clean a b m r) (n : ℕ) : Live (augment (trimmed m) r) n := by
  have sub : ∀ p, trimmed m p → augment (trimmed m) r p := fun _ k => Or.inl k
  by_cases h : Live (trimmed m) n
  · exact mono_typ h fun _ d => transfer_drop sub d
  obtain ⟨big,v,k,p,_⟩ := u n
  refine mono_typ v fun _ d => append_drop (transfer_drop sub d) ?_
  exact .inr ⟨k,.inr ⟨n,h,rfl⟩,.inl ⟨p,.inr (by omega)⟩⟩

theorem extras (u : clean a b m r) {q : ℕ} (h : added (trimmed m) r q) :
    2*m < q ∧ Rough a b q ∧ ¬q.Prime := by
  obtain ⟨n,ex,rfl⟩ := h
  obtain ⟨big,v,k,p,g⟩ := u n
  refine ⟨by omega,g,fun hp => ex ?_⟩
  exact mono_typ v fun _ d => append_drop d
    (.inr ⟨k,⟨hp,.inr (by omega)⟩,⟨p,.inr (by omega)⟩⟩)

theorem few {f : ℕ → ℕ} {P : ℕ → Prop} (h : ∀ n X, r n ≤ X → n < f X) (X : ℕ) :
    ((range (X+1)).filter (added P r)).card ≤ f X := by
  apply le_trans _ (show ((range (f X)).image (fun n => r n+n)).card ≤ f X
    from card_image_le.trans (by simp))
  apply card_le_card
  intro q hq
  obtain ⟨g,n,_,rfl⟩ := mem_filter.mp hq
  have := mem_range.mp g
  exact mem_image.mpr ⟨n,mem_range.mpr (h n X (by omega)),rfl⟩

theorem sink (u : clean a b m r) (h : 2 < m) :
    stopAt (augment (trimmed m) r) m := by
  rintro y (s|⟨k,t,_⟩)
  · omega
  rcases t with ⟨_,t⟩|t
  · omega
  have := (extras u t).1
  omega

theorem common {P : ℕ → Prop} (l : ∀ n, Live P n) (x y : ℕ) :
    ∃ z, Drop P z x ∧ Drop P z y := by
  let V := fun z => Drop P z x ∧ Drop P z y
  have h : Typical V := Typical.and (l x) (l y)
  obtain ⟨X,g⟩ := (h 0).exists
  change (failures V X).card * (Nat.log 2 X)^0 < X at g
  rw [pow_zero,mul_one] at g
  have := count_all V X
  have p : 0 < Surgery.mass V X := by omega
  obtain ⟨z,hz⟩ := card_pos.mp p
  simp only [mem_filter] at hz
  exact ⟨z,hz.2⟩

theorem linked {P : ℕ → Prop} (l : ∀ n, Live P n) (x : ℕ) : Access P x := by
  obtain ⟨z,g,k⟩ := common l x 0
  exact (along g).mp ((along k).mpr .zero)

theorem nonjoin {P : ℕ → Prop} (l : ∀ n, Live P n) (s : stopAt P m) (hm : 0 < m) :
    ∃ u, Drop P u m ∧ ¬Join P u := by
  have hz : ¬Basin P m 0 := fun d => hm.not_ge (le_drop d)
  obtain ⟨r,y,d,f,ny⟩ := outside (S:=Basin P m) (linked l m) (.stop m) hz (close_basin P m)
  obtain ⟨w,_,dw,j⟩ := exit_fork (fun _ => True) (fun _ _ _ _ => trivial)
    s ⟨r,trivial,d,y,f,ny⟩
  exact ⟨w,dw,j⟩

theorem model (h : 2 < m) (k : K < m) (raw : Abundance a b)
    (e : Expand (trimmed m)) (p : ManyParents (trimmed m))
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ P : ℕ → Prop, (∀ q ≤ K, P q ↔ q.Prime) ∧
      (∀ q, trimmed m q → P q) ∧
      (∀ q, P q → ¬q.Prime → 2*m < q ∧ Rough a b q) ∧
      (∀ X, ((range (X+1)).filter (fun q => P q ∧ ¬q.Prime)).card ≤ f X) ∧
      (∀ n, Live P n) ∧ (∀ n, Access P n) ∧ stopAt P m ∧
      (∃ u, Drop P u m ∧ ¬Join P u) := by
  have supply (n : ℕ) : ∃ x, (∀ X, x ≤ X → n < f X) ∧ 2*m < x-n ∧
      Live (trimmed m) x ∧ Gate a b n x := by
    obtain ⟨M,j⟩ := eventually_atTop.1 (hf.eventually (eventually_ge_atTop (n+1)))
    obtain ⟨x,big,v,g⟩ := pick (n:=n) raw (good_typical e p) (M+2*m+n)
    exact ⟨x,fun X i => j X (by omega),by omega,v,g⟩
  choose r u w using supply
  have c : clean a b m r := w
  have l := all_live c
  refine ⟨augment (trimmed m) r,?_,fun _ t => .inl t,?_,?_,l,linked l,sink c h,
    nonjoin l (sink c h) (by omega)⟩
  · intro q hq
    exact ⟨fun t => t.elim And.left (fun g => by have := (extras c g).1; omega),
      fun t => .inl ⟨t,.inl (by omega)⟩⟩
  · intro q t np
    exact (extras c (t.resolve_left (fun v => np v.1))).imp_right And.left
  · intro X
    refine le_trans (card_le_card ?_) (few (P:=trimmed m) u X)
    intro q hq
    obtain ⟨i,g,np⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨i,g.resolve_left (fun v => np v.1)⟩
end Xinghan.RoughLift

