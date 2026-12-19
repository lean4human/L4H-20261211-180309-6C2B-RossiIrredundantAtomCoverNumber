import Mathlib
import Target

private def rossiFlag {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.range n).erase 0).image fun i =>
    ((Finset.univ : Finset (Fin n)).filter fun j => j.val < i).image fun j => p j

private def rossiCut {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).filter fun j => j.val < i).image fun j => p j

private lemma rossiCut_card {n : ℕ} (p : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) :
    (rossiCut p i).card = i := by
  unfold rossiCut
  rw [Finset.card_image_of_injective _ p.injective]
  have hbij :
      ((Finset.univ : Finset (Fin n)).filter fun j => j.val < i).card = (Finset.range i).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro a _ b _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, lt_of_lt_of_le hk hi⟩, ?_, rfl⟩
      simp [hk]
  rw [hbij, Finset.card_range]

private lemma rossiCut_eq_of_mem_flag {n : ℕ} (p : Equiv.Perm (Fin n)) {c : Finset (Fin n)}
    (hc : c ∈ rossiFlag p) : c = rossiCut p c.card := by
  unfold rossiFlag at hc
  rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
  have hin : i < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hcard : (rossiCut p i).card = i := rossiCut_card p (le_of_lt hin)
  change rossiCut p i = rossiCut p (rossiCut p i).card
  rw [hcard]

private lemma exists_atom_of_chain {n : ℕ} (C : Finset (Finset (Fin n)))
    (hC1 : ∀ c ∈ C, 0 < c.card ∧ c.card < n)
    (hC2 : ∀ c ∈ C, ∀ d ∈ C, c ⊆ d ∨ d ⊆ c) :
    ∃ p : Equiv.Perm (Fin n), C ⊆ rossiFlag p := by
  classical
  let key : Fin n → ℕ := fun a => (C.filter fun c => a ∉ c).card
  let p : Equiv.Perm (Fin n) := Tuple.sort key
  refine ⟨p, ?_⟩
  intro c hc
  have hkey_lt : ∀ a ∈ c, ∀ b ∉ c, key a < key b := by
    intro a ha b hb
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨c, Finset.mem_filter.mpr ⟨hc, hb⟩, by simp [ha]⟩
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdC, had⟩
      refine Finset.mem_filter.mpr ⟨hdC, ?_⟩
      rcases hC2 c hc d hdC with hcd | hdc
      · exact absurd (hcd ha) had
      · exact fun hbd => hb (hdc hbd)
  have hcard_pos : 0 < c.card := (hC1 c hc).1
  have hcard_lt : c.card < n := (hC1 c hc).2
  have hc_eq : c = rossiCut p c.card := by
    have hsub : rossiCut p c.card ⊆ c := by
      intro x hx
      by_contra hxc
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hji : j.val < c.card := (Finset.mem_filter.mp hj).2
      have hle_all : ∀ a ∈ c, (p.symm a).val < j.val := by
        intro a ha
        by_contra hge
        push Not at hge
        have hmono : key (p j) ≤ key (p (p.symm a)) := Tuple.monotone_sort key hge
        rw [Equiv.apply_symm_apply] at hmono
        exact not_lt_of_ge hmono (hkey_lt a ha (p j) hxc)
      have hc_sub : c.image p.symm ⊆ (Finset.univ : Finset (Fin n)).filter fun t => t.val < j.val := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_all a ha⟩
      have hcard1 : (c.image p.symm).card ≤ ((Finset.univ : Finset (Fin n)).filter fun t => t.val < j.val).card :=
        Finset.card_le_card hc_sub
      rw [Finset.card_image_of_injective _ p.symm.injective] at hcard1
      have hcard2 : ((Finset.univ : Finset (Fin n)).filter fun t => t.val < j.val).card = j.val := by
        have h := rossiCut_card (Equiv.refl (Fin n)) (le_of_lt j.isLt)
        unfold rossiCut at h
        simpa using h
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [rossiCut_card p (le_of_lt hcard_lt)])).symm
  unfold rossiFlag
  refine Finset.mem_image.mpr ⟨c.card, ?_, hc_eq.symm⟩
  exact Finset.mem_erase.mpr ⟨Nat.ne_of_gt hcard_pos, Finset.mem_range.mpr hcard_lt⟩

private lemma exists_pair_gen_of_mem_atoms {n : ℕ} (C : Finset (Finset (Fin n)))
    (p : Equiv.Perm (Fin n)) (hp : C ⊆ rossiFlag p) :
    ∃ q : Equiv.Perm (Fin n), C ⊆ rossiFlag q ∧
      ∀ c : Finset (Fin n), c ∈ C ↔ (c ∈ rossiFlag p ∧ c ∈ rossiFlag q) := by
  classical
  let S : Finset ℕ := (C.image Finset.card) ∪ {0, n}
  have h0S : 0 ∈ S := by simp [S]
  have hnS : n ∈ S := by simp [S]
  let lo : ℕ → ℕ := fun k => (S.filter (· ≤ k)).max' ⟨0, Finset.mem_filter.mpr ⟨h0S, Nat.zero_le k⟩⟩
  let hi : ℕ → ℕ := fun k =>
    if hk : k < n then
      (S.filter (k < ·)).min' ⟨n, Finset.mem_filter.mpr ⟨hnS, hk⟩⟩
    else n
  have hlo_mem : ∀ k, lo k ∈ S := fun k =>
    (Finset.mem_filter.mp (Finset.max'_mem (S.filter (· ≤ k)) ⟨0, Finset.mem_filter.mpr ⟨h0S, Nat.zero_le k⟩⟩)).1
  have hlo_le : ∀ k, lo k ≤ k := fun k =>
    (Finset.mem_filter.mp (Finset.max'_mem (S.filter (· ≤ k)) ⟨0, Finset.mem_filter.mpr ⟨h0S, Nat.zero_le k⟩⟩)).2
  have hle_lo : ∀ k s, s ∈ S → s ≤ k → s ≤ lo k := fun k s hs hsk =>
    Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hsk⟩)
  have hhi_mem : ∀ k, k < n → hi k ∈ S := fun k hk => by
    simp only [hi, dite_eq_left hk]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  have hlt_hi : ∀ k, k < n → k < hi k := fun k hk => by
    simp only [hi, dite_eq_left hk]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hhi_le : ∀ k, k < n → ∀ s, s ∈ S → k < s → hi k ≤ s := fun k hk s hs hks => by
    simp only [hi, dite_eq_left hk]
    exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨hs, hks⟩)
  have hhi_le_n : ∀ k, k < n → hi k ≤ n := fun k hk => hhi_le k hk n hnS hk
  have hno_between : ∀ k, k < n → ∀ s ∈ S, lo k < s → hi k ≤ s := by
    intro k hk s hs hls
    by_contra hlt
    push Not at hlt
    have hsk : s ≤ k := by
      by_contra hks
      push Not at hks
      exact not_lt_of_ge (hhi_le k hk s hs hks) hlt
    exact not_lt_of_ge (hle_lo k s hs hsk) hls
  let revNat : ℕ → ℕ := fun k => lo k + hi k - 1 - k
  have hrev_bounds : ∀ k, k < n → lo k ≤ revNat k ∧ revNat k < hi k := by
    intro k hk
    have h1 : lo k ≤ k := hlo_le k
    have h2 : k < hi k := hlt_hi k hk
    dsimp [revNat]
    omega
  have hrev_lt_n : ∀ k, k < n → revNat k < n := fun k hk =>
    lt_of_lt_of_le (hrev_bounds k hk).2 (hhi_le_n k hk)
  have hlo_rev : ∀ k, k < n → lo (revNat k) = lo k := by
    intro k hk
    have hb := hrev_bounds k hk
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have h1 : hi k ≤ lo (revNat k) := hno_between k hk (lo (revNat k)) (hlo_mem _) hgt
      have h2 : lo (revNat k) ≤ revNat k := hlo_le _
      omega
    · exact hle_lo _ (lo k) (hlo_mem k) hb.1
  have hhi_rev : ∀ k, k < n → hi (revNat k) = hi k := by
    intro k hk
    have hb := hrev_bounds k hk
    have hlt := hrev_lt_n k hk
    apply le_antisymm
    · exact hhi_le _ hlt (hi k) (hhi_mem k hk) hb.2
    · exact hno_between k hk (hi (revNat k)) (hhi_mem _ hlt) (lt_of_le_of_lt hb.1 (hlt_hi _ hlt))
  have hrev_invol : ∀ k, k < n → revNat (revNat k) = k := by
    intro k hk
    have h1 := hlo_le k
    have h2 := hlt_hi k hk
    dsimp [revNat]
    rw [hlo_rev k hk, hhi_rev k hk]
    omega
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun j => ⟨revNat j.val, hrev_lt_n j.val j.isLt⟩
      invFun := fun j => ⟨revNat j.val, hrev_lt_n j.val j.isLt⟩
      left_inv := fun j => Fin.ext (hrev_invol j.val j.isLt)
      right_inv := fun j => Fin.ext (hrev_invol j.val j.isLt) }
  let q : Equiv.Perm (Fin n) := σ.trans p
  have hσ_pres : ∀ s ∈ S, ∀ j : Fin n, j.val < s ↔ (σ j).val < s := by
    intro s hs j
    constructor
    · intro hjs
      have h1 : hi j.val ≤ s := hhi_le j.val j.isLt s hs hjs
      exact lt_of_lt_of_le (hrev_bounds j.val j.isLt).2 h1
    · intro hσjs
      have h1 : hi (revNat j.val) ≤ s := hhi_le _ (hrev_lt_n j.val j.isLt) s hs hσjs
      rw [hhi_rev j.val j.isLt] at h1
      exact lt_of_lt_of_le (hlt_hi j.val j.isLt) h1
  have hcut_eq : ∀ s ∈ S, rossiCut q s = rossiCut p s := by
    intro s hs
    ext x
    simp only [rossiCut, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, q,
      Equiv.trans_apply]
    constructor
    · rintro ⟨j, hjs, rfl⟩
      exact ⟨σ j, (hσ_pres s hs j).mp hjs, rfl⟩
    · rintro ⟨j, hjs, rfl⟩
      refine ⟨σ j, (hσ_pres s hs j).mp hjs, ?_⟩
      change p (σ (σ j)) = p j
      rw [show σ (σ j) = j from Fin.ext (hrev_invol j.val j.isLt)]
  have hCq : C ⊆ rossiFlag q := by
    intro c hc
    have hcp : c ∈ rossiFlag p := hp hc
    have hceq : c = rossiCut p c.card := rossiCut_eq_of_mem_flag p hcp
    have hs : c.card ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)
    unfold rossiFlag at hcp ⊢
    rcases Finset.mem_image.mp hcp with ⟨i, hi, hic⟩
    have hin : i < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    have hcard : c.card = i := by rw [← hic]; exact rossiCut_card p (le_of_lt hin)
    refine Finset.mem_image.mpr ⟨c.card, ?_, ?_⟩
    · rwa [hcard]
    · change rossiCut q c.card = c
      rw [hcut_eq c.card hs, ← hceq]
  refine ⟨q, hCq, ?_⟩
  intro c
  constructor
  · intro hc
    exact ⟨hp hc, hCq hc⟩
  · rintro ⟨hcp, hcq⟩
    by_contra hcC
    have hceq_p : c = rossiCut p c.card := rossiCut_eq_of_mem_flag p hcp
    have hceq_q : c = rossiCut q c.card := rossiCut_eq_of_mem_flag q hcq
    have hc_not_S : c.card ∉ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmemC | hmem0n
      · rcases Finset.mem_image.mp hmemC with ⟨d, hdC, hdc⟩
        have hdeq : d = rossiCut p d.card := rossiCut_eq_of_mem_flag p (hp hdC)
        have : c = d := by rw [hceq_p, hdeq, hdc]
        exact hcC (this ▸ hdC)
      · unfold rossiFlag at hcp
        rcases Finset.mem_image.mp hcp with ⟨i, hi, hic⟩
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hin : i < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
        have hcard : c.card = i := by rw [← hic]; exact rossiCut_card p (le_of_lt hin)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0n
        omega
    unfold rossiFlag at hcp
    rcases Finset.mem_image.mp hcp with ⟨i, hi_mem, hic⟩
    have hin : i < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hi_mem)
    have hcard : c.card = i := by rw [← hic]; exact rossiCut_card p (le_of_lt hin)
    have hi_not_S : i ∉ S := hcard ▸ hc_not_S
    have hlo_lt_i : lo i < i := lt_of_le_of_ne (hlo_le i) (fun h => hi_not_S (h ▸ hlo_mem i))
    have hi_lt_hi : i < hi i := hlt_hi i hin
    let a : Fin n := ⟨lo i, lt_trans hlo_lt_i hin⟩
    have ha_in_p : p a ∈ rossiCut p i := by
      unfold rossiCut
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_lt_i⟩, rfl⟩
    have ha_in_q : p a ∈ rossiCut q i := by
      rw [← hcard, ← hceq_q, hceq_p, hcard]
      exact ha_in_p
    rcases Finset.mem_image.mp ha_in_q with ⟨j, hj, hqj⟩
    have hji : j.val < i := (Finset.mem_filter.mp hj).2
    have hσj_eq : σ j = a := p.injective hqj
    have hj_eq : j = σ a := by
      calc j = σ (σ j) := (Fin.ext (hrev_invol j.val j.isLt)).symm
        _ = σ a := by rw [hσj_eq]
    have hlo_a : lo (lo i) = lo i := le_antisymm (hlo_le _) (hle_lo _ (lo i) (hlo_mem i) (le_refl _))
    have hhi_a : hi (lo i) = hi i := by
      apply le_antisymm
      · exact hhi_le _ a.isLt (hi i) (hhi_mem i hin) (lt_trans hlo_lt_i hi_lt_hi)
      · exact hno_between i hin (hi (lo i)) (hhi_mem _ a.isLt) (hlt_hi _ a.isLt)
    have hj_val : j.val = hi i - 1 := by
      rw [hj_eq]
      change revNat (lo i) = hi i - 1
      dsimp [revNat]
      rw [hlo_a, hhi_a]
      omega
    omega

private lemma alternating_sum_powerset_eq {α : Type*} [DecidableEq α] (U : Finset α) :
    (U.powerset.sum fun S => (-1 : ℤ) ^ S.card) = if U = ∅ then 1 else 0 := by
  by_cases hU : U = ∅
  · subst hU; simp
  · rw [ite_eq_right hU]
    have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
    rcases hne with ⟨x, hx⟩
    have hpart : U.powerset = (U.erase x).powerset ∪ ((U.erase x).powerset.image (insert x)) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hSU
        by_cases hxS : x ∈ S
        · right
          refine ⟨S.erase x, ?_, Finset.insert_erase hxS⟩
          exact Finset.erase_subset_erase x hSU
        · left
          exact Finset.subset_erase.mpr ⟨hSU, hxS⟩
      · rintro (h | ⟨T, hT, rfl⟩)
        · exact h.trans (Finset.erase_subset x U)
        · exact Finset.insert_subset_iff.mpr ⟨hx, hT.trans (Finset.erase_subset x U)⟩
    have hdisj : Disjoint (U.erase x).powerset ((U.erase x).powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      have hx_not : x ∉ insert x T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS1 h)).1 rfl
      exact hx_not (Finset.mem_insert_self x T)
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero ?_
      intro T hT
      have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      rw [Finset.card_insert_of_notMem hxT, pow_succ]
      ring
    · intro A hA B hB hab
      have hxA : x ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).1 rfl
      have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
      have := congrArg (fun S => S.erase x) hab
      simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n _hn
  dsimp only
  intro x hx
  cases x with
  | none =>
    refine ⟨⟨∅, ⟨by simp, by simp⟩, rfl⟩, ?_⟩
    intro k _
    exact Nat.zero_le k
  | some C =>
    rcases hx C rfl with ⟨hC1, hC2⟩
    let Atom := Equiv.Perm (Fin n)
    let atoms : Finset Atom := Finset.univ.filter fun p => C ⊆ rossiFlag p
    let generates : Finset Atom → Prop := fun A =>
      A.Nonempty ∧ ∀ c : Finset (Fin n), c ∈ C ↔ ∀ p ∈ A, c ∈ rossiFlag p
    let irredundant : Finset Atom → Prop := fun A =>
      A ⊆ atoms ∧ generates A ∧ ∀ B : Finset Atom, B ⊂ A → ¬ generates B
    let covers : Finset (Finset Atom) → Prop := fun F =>
      (∀ A ∈ F, irredundant A) ∧ ∀ p ∈ atoms, ∃ A ∈ F, p ∈ A
    let generatorCount : Finset Atom → ℕ := fun T =>
      (T.powerset.filter fun A =>
        generates A ∧ ∀ p ∈ A, ¬ generates (A.erase p)).card
    let orderedCoverCount : ℕ → ℤ := fun k =>
      atoms.powerset.sum fun T =>
        (-1 : ℤ) ^ (atoms.card - T.card) * (generatorCount T : ℤ) ^ k
    let answer : ℕ :=
      (Finset.range atoms.card).sum fun k =>
        if orderedCoverCount k = 0 then 1 else 0
    dsimp only
    suffices hgoal : IsLeast { k : ℕ | ∃ F : Finset (Finset Atom), covers F ∧ F.card = k } answer by
      convert hgoal <;> simp [rossiFlag]
    have hirred_iff : ∀ A : Finset Atom, A ⊆ atoms →
        ((generates A ∧ ∀ p ∈ A, ¬ generates (A.erase p)) ↔ irredundant A) := by
      intro A hA
      constructor
      · rintro ⟨hgen, hmin⟩
        refine ⟨hA, hgen, ?_⟩
        intro B hBA hgenB
        rcases Finset.exists_of_ssubset hBA with ⟨p, hpA, hpB⟩
        have hBsub : B ⊆ A.erase p := Finset.subset_erase.mpr ⟨hBA.subset, hpB⟩
        apply hmin p hpA
        refine ⟨hgenB.1.mono hBsub, ?_⟩
        intro c
        constructor
        · intro hcC q hq
          have hq_atoms : q ∈ atoms := hA (Finset.erase_subset p A hq)
          exact (Finset.mem_filter.mp hq_atoms).2 hcC
        · intro hq_all
          exact (hgenB.2 c).mpr (fun q hqB => hq_all q (hBsub hqB))
      · rintro ⟨_, hgen, hmin⟩
        exact ⟨hgen, fun p hp => hmin (A.erase p) (Finset.erase_ssubset hp)⟩
    let I : Finset (Finset Atom) := atoms.powerset.filter irredundant
    have hgenCount_eq : ∀ T ∈ atoms.powerset, generatorCount T = (I.filter fun A => A ⊆ T).card := by
      intro T hT
      have hTsub : T ⊆ atoms := Finset.mem_powerset.mp hT
      dsimp [generatorCount]
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, I]
      constructor
      · rintro ⟨hAT, hcond⟩
        have hAsub : A ⊆ atoms := hAT.trans hTsub
        exact ⟨⟨hAsub, (hirred_iff A hAsub).mp hcond⟩, hAT⟩
      · rintro ⟨⟨hAsub, hirr⟩, hAT⟩
        exact ⟨hAT, (hirred_iff A hAsub).mpr hirr⟩
    have hocc_eq : ∀ k : ℕ,
        orderedCoverCount k =
          (((Fintype.piFinset fun _ : Fin k => I).filter
            fun f => Finset.univ.biUnion f = atoms).card : ℤ) := by
      intro k
      let P := Fintype.piFinset (fun _ : Fin k => I)
      have hpow : ∀ T ∈ atoms.powerset,
          (generatorCount T : ℤ) ^ k =
            ∑ f ∈ P, if Finset.univ.biUnion f ⊆ T then (1 : ℤ) else 0 := by
        intro T hT
        rw [hgenCount_eq T hT]
        have hcard :
            ((I.filter fun A => A ⊆ T).card) ^ k =
              (P.filter fun f => Finset.univ.biUnion f ⊆ T).card := by
          have h1 : (Fintype.piFinset (fun _ : Fin k => I.filter fun A => A ⊆ T)).card =
              ((I.filter fun A => A ⊆ T).card) ^ k := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← h1]
          congr 1
          ext f
          simp only [P, Finset.mem_filter, Fintype.mem_piFinset, Finset.biUnion_subset_iff_forall_subset]
          constructor
          · intro hf
            exact ⟨fun i => (hf i).1, fun i _ => (hf i).2⟩
          · rintro ⟨hf1, hf2⟩ i
            exact ⟨hf1 i, hf2 i (Finset.mem_univ i)⟩
        rw [← Nat.cast_pow, hcard, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      have hsum :
          orderedCoverCount k =
            ∑ f ∈ P, ∑ T ∈ atoms.powerset,
              if Finset.univ.biUnion f ⊆ T then (-1 : ℤ) ^ (atoms.card - T.card) else 0 := by
        dsimp [orderedCoverCount]
        calc
          ∑ T ∈ atoms.powerset, (-1 : ℤ) ^ (atoms.card - T.card) * (generatorCount T : ℤ) ^ k
              = ∑ T ∈ atoms.powerset, (-1 : ℤ) ^ (atoms.card - T.card) *
                  ∑ f ∈ P, (if Finset.univ.biUnion f ⊆ T then (1 : ℤ) else 0) := by
                    refine Finset.sum_congr rfl fun T hT => ?_
                    rw [hpow T hT]
          _ = ∑ T ∈ atoms.powerset, ∑ f ∈ P,
                if Finset.univ.biUnion f ⊆ T then (-1 : ℤ) ^ (atoms.card - T.card) else 0 := by
                  refine Finset.sum_congr rfl fun T _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun f _ => ?_
                  split_ifs <;> ring
          _ = _ := Finset.sum_comm
      rw [hsum]
      have hinner : ∀ f ∈ P,
          (∑ T ∈ atoms.powerset,
            if Finset.univ.biUnion f ⊆ T then (-1 : ℤ) ^ (atoms.card - T.card) else 0) =
          if Finset.univ.biUnion f = atoms then (1 : ℤ) else 0 := by
        intro f hf
        let U := Finset.univ.biUnion f
        have hUsub : U ⊆ atoms := by
          refine Finset.biUnion_subset.mpr fun i _ => ?_
          have hfi : f i ∈ I := (Fintype.mem_piFinset.mp hf) i
          exact Finset.mem_powerset.mp (Finset.mem_filter.mp hfi).1
        have hrew :
            (∑ T ∈ atoms.powerset,
              if U ⊆ T then (-1 : ℤ) ^ (atoms.card - T.card) else 0) =
            ∑ S ∈ (atoms \ U).powerset, (-1 : ℤ) ^ S.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun T _ => atoms \ T) ?_ ?_ ?_ ?_
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨hTpow, hUT⟩
            exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (le_refl _) hUT)
          · intro T1 hT1 T2 hT2 heq
            have h1 : T1 ⊆ atoms := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1
            have h2 : T2 ⊆ atoms := Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1
            calc T1 = atoms \ (atoms \ T1) := (Finset.sdiff_sdiff_eq_self h1).symm
              _ = atoms \ (atoms \ T2) := by rw [heq]
              _ = T2 := Finset.sdiff_sdiff_eq_self h2
          · intro S hS
            have hSsub : S ⊆ atoms \ U := Finset.mem_powerset.mp hS
            have hSatoms : S ⊆ atoms := hSsub.trans Finset.sdiff_subset
            refine ⟨atoms \ S, ?_, Finset.sdiff_sdiff_eq_self hSatoms⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
            intro u hu
            refine Finset.mem_sdiff.mpr ⟨hUsub hu, ?_⟩
            intro huS
            exact (Finset.mem_sdiff.mp (hSsub huS)).2 hu
          · intro T hT
            have hTsub : T ⊆ atoms := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
        rw [hrew, alternating_sum_powerset_eq]
        have heq_iff : atoms \ U = ∅ ↔ U = atoms := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          exact ⟨fun h => Finset.Subset.antisymm hUsub h, fun h => h ▸ le_refl _⟩
        by_cases h : U = atoms
        · rw [ite_eq_left (heq_iff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hc => h (heq_iff.mp hc)), ite_eq_right h]
      rw [Finset.sum_congr rfl hinner, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    have hatoms_ne : atoms.Nonempty := by
      rcases exists_atom_of_chain C hC1 hC2 with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hevery_covered : ∀ p ∈ atoms, ∃ A ∈ I, p ∈ A := by
      intro p hp
      have hCp : C ⊆ rossiFlag p := (Finset.mem_filter.mp hp).2
      rcases exists_pair_gen_of_mem_atoms C p hCp with ⟨q, hCq, hgen_pq⟩
      have hq : q ∈ atoms := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCq⟩
      by_cases hpq : p = q
      · subst hpq
        refine ⟨{p}, ?_, Finset.mem_singleton_self p⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp), ?_⟩
        refine ⟨Finset.singleton_subset_iff.mpr hp, ⟨Finset.singleton_nonempty p, ?_⟩, ?_⟩
        · intro c; simp [hgen_pq c]
        · intro B hB hgenB
          have hBempty : B = ∅ := Finset.eq_empty_of_ssubset_singleton hB
          subst hBempty
          exact Finset.not_nonempty_empty hgenB.1
      · by_cases hgen_p : generates {p}
        · refine ⟨{p}, ?_, Finset.mem_singleton_self p⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp), ?_⟩
          refine ⟨Finset.singleton_subset_iff.mpr hp, hgen_p, ?_⟩
          intro B hB hgenB
          have hBempty : B = ∅ := Finset.eq_empty_of_ssubset_singleton hB
          subst hBempty
          exact Finset.not_nonempty_empty hgenB.1
        · have hgen_q_not : ¬ generates {q} := by
            intro hgen_q
            have hflag_q : rossiFlag q = C := by
              ext c
              have h := hgen_q.2 c
              simpa using h.symm
            have hcard_eq : (rossiFlag p).card = (rossiFlag q).card := by
              have hcard_flag : ∀ r : Equiv.Perm (Fin n), (rossiFlag r).card = n - 1 := by
                intro r
                unfold rossiFlag
                rw [Finset.card_image_of_injOn]
                · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
                · intro i hi j hj hij
                  have hi' : i < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
                  have hj' : j < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
                  have h1 := rossiCut_card r (le_of_lt hi')
                  have h2 := rossiCut_card r (le_of_lt hj')
                  change rossiCut r i = rossiCut r j at hij
                  rw [← h1, hij, h2]
              rw [hcard_flag p, hcard_flag q]
            have hflag_p : rossiFlag p = C :=
              (Finset.eq_of_subset_of_card_le hCp (by rw [← hflag_q, hcard_eq])).symm
            apply hgen_p
            refine ⟨Finset.singleton_nonempty p, ?_⟩
            intro c
            simp [← hflag_p]
          have hpair_sub : ({p, q} : Finset Atom) ⊆ atoms := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          have hpair_gen : generates {p, q} := by
            refine ⟨Finset.insert_nonempty p {q}, ?_⟩
            intro c
            simp [hgen_pq c]
          refine ⟨{p, q}, ?_, Finset.mem_insert_self p {q}⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hpair_sub, ?_⟩
          refine (hirred_iff {p, q} hpair_sub).mp ⟨hpair_gen, ?_⟩
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with hrp | hrq
          · rw [hrp]
            have : ({p, q} : Finset Atom).erase p = {q} := by
              ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl⟩
                · exact absurd rfl h1
                · rfl
              · rintro rfl
                exact ⟨Ne.symm hpq, Or.inr rfl⟩
            rw [this]
            exact hgen_q_not
          · rw [hrq]
            have : ({p, q} : Finset Atom).erase q = {p} := by
              ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl⟩
                · rfl
                · exact absurd rfl h1
              · rintro rfl
                exact ⟨hpq, Or.inl rfl⟩
            rw [this]
            exact hgen_p
    have hexists_cover : ∃ k ≤ atoms.card, ∃ F : Finset (Finset Atom), covers F ∧ F.card = k := by
      let f : Atom → Finset Atom := fun p =>
        if hp : p ∈ atoms then Classical.choose (hevery_covered p hp) else ∅
      let F : Finset (Finset Atom) := atoms.image f
      refine ⟨F.card, Finset.card_image_le, F, ?_, rfl⟩
      refine ⟨?_, ?_⟩
      · intro A hA
        rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
        simp only [f, dite_eq_left hp]
        exact (Finset.mem_filter.mp (Classical.choose_spec (hevery_covered p hp)).1).2
      · intro p hp
        refine ⟨f p, Finset.mem_image_of_mem f hp, ?_⟩
        simp only [f, dite_eq_left hp]
        exact (Classical.choose_spec (hevery_covered p hp)).2
    have hS_ne : ∃ k, ∃ F : Finset (Finset Atom), covers F ∧ F.card = k := by
      rcases hexists_cover with ⟨k, _, hF⟩
      exact ⟨k, hF⟩
    let kmin : ℕ := Nat.find hS_ne
    have hkmin_spec : ∃ F : Finset (Finset Atom), covers F ∧ F.card = kmin := Nat.find_spec hS_ne
    have hkmin_le : ∀ k, (∃ F : Finset (Finset Atom), covers F ∧ F.card = k) → kmin ≤ k :=
      fun k hk => Nat.find_min' hS_ne hk
    have hkmin_le_atoms : kmin ≤ atoms.card := by
      rcases hexists_cover with ⟨k, hkle, hFk⟩
      exact le_trans (hkmin_le k hFk) hkle
    have hkmin_pos : 0 < kmin := by
      by_contra h0
      have hk0 : kmin = 0 := Nat.eq_zero_of_not_pos h0
      rcases hkmin_spec with ⟨F, hcov, hcard⟩
      rw [hk0, Finset.card_eq_zero] at hcard
      subst hcard
      rcases hatoms_ne with ⟨p, hp⟩
      rcases hcov.2 p hp with ⟨A, hA, _⟩
      exact Finset.notMem_empty A hA
    have hocc_zero_iff : ∀ k : ℕ, orderedCoverCount k = 0 ↔ k < kmin := by
      intro k
      rw [hocc_eq k]
      simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro hnone
        by_contra hge
        push Not at hge
        rcases hkmin_spec with ⟨F, hcov, hcard⟩
        have hFsub : F ⊆ I := by
          intro A hA
          have hirr := hcov.1 A hA
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hirr.1, hirr⟩
        have hFne : F.Nonempty := Finset.card_pos.mp (hcard ▸ hkmin_pos)
        rcases hFne with ⟨A0, hA0⟩
        have hEquiv : Nonempty (Fin kmin ≃ F) := by
          rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hcard]
        rcases hEquiv with ⟨e⟩
        let g : Fin k → Finset Atom := fun i =>
          if hi : i.val < kmin then (e ⟨i.val, hi⟩).1 else A0
        have hgP : g ∈ Fintype.piFinset (fun _ : Fin k => I) := by
          rw [Fintype.mem_piFinset]
          intro i
          dsimp [g]
          split_ifs with hi
          · exact hFsub (e ⟨i.val, hi⟩).2
          · exact hFsub hA0
        have hgunion : Finset.univ.biUnion g = atoms := by
          apply Finset.Subset.antisymm
          · refine Finset.biUnion_subset.mpr fun i _ => ?_
            exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hgP i)).1
          · intro p hp
            rcases hcov.2 p hp with ⟨A, hAF, hpA⟩
            let idx : Fin kmin := e.symm ⟨A, hAF⟩
            have hidx_lt : idx.val < k := lt_of_lt_of_le idx.isLt hge
            refine Finset.mem_biUnion.mpr ⟨⟨idx.val, hidx_lt⟩, Finset.mem_univ _, ?_⟩
            dsimp [g]
            simp only [idx.isLt]
            have : e idx = ⟨A, hAF⟩ := Equiv.apply_symm_apply e ⟨A, hAF⟩
            simpa [idx, this] using hpA
        exact hnone hgP hgunion
      · intro hlt f hf hunion
        let F : Finset (Finset Atom) := Finset.univ.image f
        have hcov : covers F := by
          refine ⟨?_, ?_⟩
          · intro A hA
            rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
            exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
          · intro p hp
            rw [← hunion] at hp
            rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
            exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hpi⟩
        have hcard_le : F.card ≤ k := by
          calc F.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
            _ = k := by simp
        have hge : kmin ≤ F.card := hkmin_le F.card ⟨F, hcov, rfl⟩
        omega
    have hanswer_eq : answer = kmin := by
      dsimp [answer]
      have hcongr :
          (∑ k ∈ Finset.range atoms.card, if orderedCoverCount k = 0 then 1 else 0) =
            ∑ k ∈ Finset.range atoms.card, if k < kmin then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : orderedCoverCount k = 0
        · rw [ite_eq_left h, ite_eq_left ((hocc_zero_iff k).mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun hc => h ((hocc_zero_iff k).mpr hc))]
      rw [hcongr, ← Finset.card_filter]
      have hfilt : (Finset.range atoms.card).filter (· < kmin) = Finset.range kmin := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range]
    rw [hanswer_eq]
    exact ⟨hkmin_spec, fun k hk => hkmin_le k hk⟩
