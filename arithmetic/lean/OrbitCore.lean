import PeakDescent

namespace Xinghan.Orbit
open PrimeStep PeakDescent Finset
open scoped Classical

variable {B x y m n : ℕ}

noncomputable def dark (B : ℕ) : Finset ℕ := (range (B+1)).filter (fun x => ¬ Ground x)
noncomputable def children (x : ℕ) := (range x).filter (Fall x)
noncomputable def parents (B y : ℕ) := (range (B+1)).filter (fun x => Fall x y)

theorem dm : x ∈ dark B ↔ x ≤ B ∧ ¬Ground x := by simp [dark]
theorem cm : y ∈ children x ↔ Fall x y := by
  simp only [children, mem_filter, mem_range]
  exact ⟨And.right,fun f => ⟨f.lt,f⟩⟩
theorem pm : x ∈ parents B y ↔ x ≤ B ∧ Fall x y := by simp [parents]

theorem down (hx : ¬Ground x) (f : Fall x y) : ¬Ground y :=
  fun h => hx (.cons f h)

theorem below (hx : ¬Ground x) : children x ⊆ dark (x-1) := by
  intro y hy
  have f := cm.mp hy
  exact dm.mpr ⟨by have := f.lt;omega,down hx f⟩

/-- A test using only the total number of children and the previously
retained vertices. If the count is large the intersection is unnecessary. -/
theorem update (hx : 0 < x) :
    ¬Ground x ↔ (children x).card = ((dark (x-1)).filter (Fall x)).card := by
  have sub : (dark (x-1)).filter (Fall x) ⊆ children x :=
    fun _ h => cm.mpr (mem_filter.mp h).2
  constructor
  · intro hg
    have eq := Subset.antisymm sub (show children x ⊆ (dark (x-1)).filter (Fall x) from
      fun _ h => mem_filter.mpr ⟨below hg h,cm.mp h⟩)
    rw [eq]
  intro h hg
  have eq := eq_of_subset_of_card_le sub h.le
  cases hg with
  | stop => omega
  | cons f d =>
    have hy := (mem_filter.mp (eq.symm ▸ cm.mpr f)).1
    exact (dm.mp hy).2 d

theorem skip (h : (dark (x-1)).card < (children x).card) : Ground x :=
  Classical.byContradiction fun hn => h.not_ge (card_le_card (below hn))

/-- Touching a parent outside the retained region. -/
def Entry (B y : ℕ) := ¬Ground y ∧
  ((dark B).filter (fun x => Fall x y)).card < (parents B y).card

theorem entry : Entry B y ↔ ¬Ground y ∧ ∃ x ≤ B, Fall x y ∧ Ground x := by
  unfold Entry
  apply and_congr_right
  intro _
  let U := (dark B).filter (fun x => Fall x y)
  have hu (x) : x ∈ U ↔ x ≤ B ∧ ¬Ground x ∧ Fall x y := by
    simp only [U,mem_filter,dm,and_assoc]
  have sub : U ⊆ parents B y := by
    intro x h
    obtain ⟨a,b,c⟩ := (hu x).mp h
    exact pm.mpr ⟨a,c⟩
  constructor
  · intro h
    by_contra! hn
    have t : parents B y ⊆ U := by
      intro x hx
      obtain ⟨a,b⟩ := pm.mp hx
      exact (hu x).mpr ⟨a,hn _ a b,b⟩
    exact (not_lt_of_ge (card_le_card t)) h
  rintro ⟨x,hx,e,g⟩
  apply card_lt_card
  exact ⟨sub,fun t => ((hu x).mp (t (pm.mpr ⟨hx,e⟩))).2.1 g⟩

inductive Visit (B : ℕ) : ℕ → Prop where
  | enter {y : ℕ} : Entry B y → Visit B y
  | up {x y : ℕ} : x ∈ dark B → Fall x y → Visit B y → Visit B x
  | down {x y : ℕ} : x ∈ dark B → Fall x y → Visit B x → Visit B y

theorem project (d : Cap B x) (hx : ¬Ground x) : Visit B x := by
  induction d with
  | zero => exact (hx (.stop 0)).elim
  | up e b _ ih => exact .up (dm.mpr ⟨b,hx⟩) e (ih (down hx e))
  | @down u v e b _ ih =>
    by_cases hu : Ground u
    · exact .enter (entry.mpr ⟨hx,u,b,e,hu⟩)
    exact .down (dm.mpr ⟨b,hu⟩) e (ih hu)

theorem restore (d : Visit B x) : Cap B x ∧ ¬Ground x := by
  induction d with
  | enter h =>
    obtain ⟨hx,u,b,e,g⟩ := entry.mp h
    exact ⟨.down e b (g.cap b),hx⟩
  | up h e _ ih => exact ⟨.up e (dm.mp h).1 ih.1,(dm.mp h).2⟩
  | down h e _ ih => exact ⟨.down e (dm.mp h).1 ih.1,down ih.2 e⟩

theorem prefix_test (hb : x ≤ B) : Cap B x ↔ Ground x ∨ Visit B x := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr (project h)
  rintro (h|h)
  · exact h.cap hb
  exact (restore h).1

theorem reach_test : (∀ x, PrimeReach x) ↔ ∀ x, ¬Ground x → ∃ B, Visit B x := by
  constructor
  · intro h x bad
    obtain ⟨b,hb⟩ := reach_iff.mp (h x)
    exact ⟨b,project hb bad⟩
  intro h x
  by_cases g : Ground x
  · exact (g.cap le_rfl).ambient
  obtain ⟨b,v⟩ := h x g
  exact (restore v).1.ambient

theorem no_entry : (∀ y, ¬Entry B y) ↔ ∀ x ≤ B, ¬Mixed x := by
  constructor
  · rintro h x hx ⟨u,v,e,f,g,k⟩
    exact h v (entry.mpr ⟨k,x,hx,f,.cons e g⟩)
  intro h y p
  obtain ⟨k,x,hx,e,g⟩ := entry.mp p
  exact k (branchGround (h _ hx) g e)

/-- Local confluence on the entire prefix uses only the absence of a
boundary contact and the confluence tests inside the small region. -/
theorem local_test : (∀ x ≤ B, JoinAt x) ↔
    (∀ y, ¬Entry B y) ∧ ∀ x ∈ dark B, JoinAt x := by
  constructor
  · intro h
    refine ⟨no_entry.mpr ?_,fun x hx => h x (dm.mp hx).1⟩
    intro r hr hr'
    let e : ∃ r, Mixed r := ⟨r,hr'⟩
    exact firstConflict (Nat.find_spec e) (fun i hi => Nat.find_min e hi)
      (h _ ((Nat.find_min' e hr').trans hr))
  rintro ⟨h,f⟩ x hx
  by_cases hg : Ground x
  · intro u v a b
    have t := no_entry.mp h x hx
    exact ⟨0,branchGround t hg a,branchGround t hg b⟩
  exact f x (dm.mpr ⟨hx,hg⟩)

theorem global_test (reach : ∀ x, PrimeReach x) :
    BinaryGoldbach ↔ ∀ B y, ¬Entry B y := by
  constructor
  · intro g b y e
    exact e.1 (goldbach_iff_ground.mp g y)
  intro h
  apply goldbach_iff_ground.mpr
  intro n
  obtain ⟨B,b⟩ := reach_iff.mp (reach n)
  exact capGround b (no_entry.mp (h B))

theorem all_cuts {r : ℕ} {S : Finset ℕ} (c : Cut r S) : S ⊆ dark (r-1) := by
  intro z hz
  obtain ⟨h,k⟩ := c.inside z hz
  exact dm.mpr ⟨by omega,fun d => by have := c.inside _ ((c.follow k d).mp hz);omega⟩

end Xinghan.Orbit
