#!/usr/bin/env ruby
# frozen_string_literal: true

# Supplement the unchanged upstream template and v0.4 schema validators.
# Palomar project authors and responsible maintainers are people; AI assistance
# belongs in automation metadata. This is a check for explicit system labels,
# not an identity check or a general algorithm for recognizing human names.
require_relative "validate-formalization"

module SubmissionMetadata
  HUMAN_FIELDS = %w[authors responsible_maintainers].freeze
  EXPLICIT_SYSTEM_LABEL = /\b(?:codex|chatgpt|openai|anthropic|llm|gpt[-\s]?\d[\w.-]*|ai\s+(?:assistant|agent|system|model|generated)|artificial\s+intelligence|language\s+model|agent\s+system|chatbot)\b/i
  STANDALONE_SYSTEM_NAME = /\Agpt\z/i
  AI_QUALIFIER = /\([^)]*\bAI\b[^)]*\)/i
  BLANK_NAME = /\A[[:space:]\u001C-\u001F]*\z/

  def self.validate_yaml_structure(path)
    stream = Psych.parse_stream(File.read(path, encoding: Encoding::UTF_8))
    unless stream.children.length == 1
      raise FormalizationTemplate::ValidationError, "#{path} must contain exactly one YAML document"
    end
    loader = Psych::ClassLoader::Restricted.new([], [])
    key_reader = Psych::Visitors::NoAliasRuby.new(Psych::ScalarScanner.new(loader), loader)
    check_node = lambda do |node, location|
      case node
      when Psych::Nodes::Mapping
        seen = {}
        node.children.each_slice(2) do |key, value|
          unless key.is_a?(Psych::Nodes::Scalar)
            raise FormalizationTemplate::ValidationError, "#{path} #{location} has a non-scalar YAML key"
          end
          if key.value == "<<"
            raise FormalizationTemplate::ValidationError, "#{path} #{location} contains a forbidden YAML merge key (<<)"
          end
          semantic_key = key_reader.accept(key)
          if seen.key?(semantic_key)
            raise FormalizationTemplate::ValidationError,
                  "#{path} #{location} contains duplicate YAML key #{key.value.inspect} (line #{key.start_line + 1})"
          end
          seen[semantic_key] = true
          check_node.call(value, "#{location}.#{key.value}")
        end
      when Psych::Nodes::Sequence
        node.children.each_with_index { |child, index| check_node.call(child, "#{location}[#{index}]") }
      else
        (node.children || []).each { |child| check_node.call(child, location) }
      end
    end
    check_node.call(stream, "$")
  end

  def self.validate(path)
    document = FormalizationTemplate.load_document(path)
    validate_yaml_structure(path)
    errors = HUMAN_FIELDS.flat_map do |field|
      location = "$.project.#{field}"
      entries = document.dig("project", field)
      unless entries.is_a?(Array) && !entries.empty?
        next ["#{location} must be a nonempty list of human names"]
      end

      entries.each_with_index.map do |entry, index|
        entry_location = "#{location}[#{index}]"
        if !entry.is_a?(String) || entry.match?(BLANK_NAME)
          "#{entry_location} must be a nonempty human name"
        elsif entry.match?(EXPLICIT_SYSTEM_LABEL) || entry.match?(AI_QUALIFIER) ||
              entry.strip.match?(STANDALONE_SYSTEM_NAME) || entry.strip == "AI"
          "#{entry_location} contains an explicit AI/system label: #{entry.inspect}"
        end
      end.compact
    end
    return if errors.empty?

    raise FormalizationTemplate::ValidationError, <<~MESSAGE.chomp
      #{path} does not satisfy the submission's human attribution requirements:
      #{errors.map { |error| "  #{error}" }.join("\n")}
      Confirm the human authors and responsible maintainers. Record AI systems under automation.methods or automation.notes.
      This check rejects explicit AI/system labels; it does not verify identity, consent, review, or endorsement.
    MESSAGE
  end

  def self.run_cli(arguments, output: $stdout, errors: $stderr)
    if arguments.length > 1 || arguments.any? { |argument| argument.start_with?("-") }
      errors.puts "Usage: #{File.basename($PROGRAM_NAME)} [formalization.yaml]"
      return 2
    end
    path = arguments.fetch(0, "formalization.yaml")
    validate(path)
    output.puts "#{path}: human attribution lists are nonempty and contain no recognized explicit AI/system labels"
    0
  rescue FormalizationTemplate::ValidationError => error
    errors.puts error.message
    1
  end
end

exit SubmissionMetadata.run_cli(ARGV) if $PROGRAM_NAME == __FILE__
