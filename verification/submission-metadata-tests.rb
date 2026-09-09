# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "tempfile"
require_relative "../scripts/validate-submission-metadata"

class SubmissionMetadataTest < Minitest::Test
  SCRIPT = File.expand_path("../scripts/validate-submission-metadata.rb", __dir__)

  def document(authors: ["Example Researcher"], maintainers: ["Example Researcher"])
    {
      "project" => {"authors" => authors, "responsible_maintainers" => maintainers},
      "classification" => {}, "automation" => {"notes" => "Assisted by Codex (OpenAI)."}, "review" => {}
    }.to_yaml
  end

  def metadata(contents)
    Tempfile.create(["submission-metadata", ".yaml"]) do |file|
      file.write(contents)
      file.flush
      yield file.path
    end
  end

  def failure(contents)
    metadata(contents) do |path|
      return assert_raises(FormalizationTemplate::ValidationError) { SubmissionMetadata.validate(path) }
    end
  end

  def test_accepts_human_lists_and_ai_disclosure_in_automation
    metadata(document(authors: ["Bochao Kong", "Claude Shannon", "Ai Weiwei", "Ai", "Claude", "Gemini"])) do |path|
      assert_nil SubmissionMetadata.validate(path)
    end
  end

  def test_rejects_previous_ai_only_author_and_empty_maintainers_together
    error = failure(document(authors: ["Codex (OpenAI AI agent system)"], maintainers: []))
    assert_includes error.message, "$.project.authors[0] contains an explicit AI/system label"
    assert_includes error.message, "$.project.responsible_maintainers must be a nonempty list"
    assert_includes error.message, "automation.methods or automation.notes"
    assert_includes error.message, "does not verify identity"
  end

  def test_requires_nonempty_lists_in_both_fields
    [nil, [], "Example Researcher"].each do |bad|
      assert_includes failure(document(authors: bad)).message, "$.project.authors must be a nonempty list"
      assert_includes failure(document(maintainers: bad)).message, "$.project.responsible_maintainers must be a nonempty list"
    end
  end

  def test_rejects_empty_and_nontext_entries
    [nil, 42, "", "  \t ", "\u00A0", "\u2003", "\u3000", {"name" => "Example Researcher"}].each do |bad|
      assert_includes failure(document(authors: [bad])).message, "$.project.authors[0] must be a nonempty human name"
      assert_includes failure(document(maintainers: [bad])).message, "$.project.responsible_maintainers[0] must be a nonempty human name"
    end
  end

  def test_rejects_explicit_system_names_in_either_list
    ["ChatGPT", "GPT-6", "OpenAI", "Codex", "An AI assistant", "Language Model", "GPT",
     "AI", "Claude (AI)", "Gemini (AI)", "Gemini (Google AI)"].each do |name|
      assert_includes failure(document(authors: [name])).message, "contains an explicit AI/system label"
      assert_includes failure(document(maintainers: [name])).message, "contains an explicit AI/system label"
    end
  end

  def test_rejects_duplicate_keys_before_yaml_can_silently_override_them
    contents = document.sub("  authors:", "  authors: [ChatGPT]\n  authors:")
    assert_includes failure(contents).message, 'duplicate YAML key "authors"'
    nested = document.sub("automation:\n", "automation:\n  detail:\n    name: first\n    name: second\n")
    assert_includes failure(nested).message, '$.automation.detail contains duplicate YAML key "name"'
  end

  def test_rejects_inline_merge_keys_and_multiple_yaml_documents
    merged = document.sub("project:\n", "project:\n  <<: {authors: [ChatGPT]}\n")
    assert_includes failure(merged).message, "forbidden YAML merge key"
    assert_includes failure(document + "---\nproject: {}\n").message, "exactly one YAML document"
  end

  def test_compares_yaml_keys_by_their_parsed_meaning
    [["true", "True"], ["11", "0xB"]].each do |first, second|
      contents = document.sub("classification: {}", "classification:\n  #{first}: first\n  #{second}: second")
      assert_includes failure(contents).message, "duplicate YAML key"
    end
    contents = document.sub("classification: {}", "classification:\n  true: first\n  \"true\": second")
    metadata(contents) { |path| assert_nil SubmissionMetadata.validate(path) }
  end

  def test_cli_reports_real_rejection_and_success
    metadata(document(maintainers: [])) do |path|
      output, errors, status = Open3.capture3(RbConfig.ruby, SCRIPT, path)
      assert_equal 1, status.exitstatus
      assert_empty output
      assert_includes errors, "responsible_maintainers"
    end
    metadata(document) do |path|
      output, errors, status = Open3.capture3(RbConfig.ruby, SCRIPT, path)
      assert_equal 0, status.exitstatus
      assert_empty errors
      assert_includes output, "contain no recognized explicit AI/system labels"
    end
  end
end
